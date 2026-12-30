import Mathlib

open scoped Cardinal
open Filter Topology

namespace Erdos261

def Erdos261InfiniteRepresentation (x : ℚ) (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (1 ≤ a) ∧ Summable (fun k => (a k) / (2 ^ (a k) : ℚ)) ∧
    x = ∑' k, (a k) / (2 ^ (a k) : ℚ)

namespace Fold

def orbit : ℕ → ℕ
  | 0 => 0
  | n+1 => (2 * (orbit n : ℤ) - (n+1 : ℤ)).natAbs

def zeros : Set ℕ := {n | orbit n = 0}

theorem orbit_le (n : ℕ) : orbit n ≤ n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [orbit]; omega

def step (n : ℕ) (z : ℤ) (b : Bool) : ℤ :=
  if b then 2*z - (n+1 : ℤ) else 2*z + (n+1 : ℤ)

def balance (d : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | n+1 => step n (balance d n) (d n)

def pick (z : ℤ) (b : Bool) : Bool := if z = 0 then b else decide (0 < z)

def run (p : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | n+1 => step n (run p n) (pick (run p n) (p n))

def digits (p : ℕ → Bool) (n : ℕ) := pick (run p n) (p n)

lemma run_eq (p : ℕ → Bool) (n : ℕ) : run p n = balance (digits p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [balance, ← ih]; rfl

lemma abs_run (p : ℕ → Bool) (n : ℕ) : (run p n).natAbs = orbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, ← ih, run]
    by_cases h : run p n = 0
    · simp [pick, h, step]; split <;> omega
    · simp only [step, pick, ite_eq_right h, decide_eq_true_eq]
      split <;> omega

lemma digit_at_zero (p : ℕ → Bool) (n : ℕ) (hn : n ∈ zeros) :
    digits p n = p n := by
  change orbit n = 0 at hn
  have h := abs_run p n
  have hz : run p n = 0 := by omega
  simp [digits, pick, hz]

noncomputable def term (d : ℕ → Bool) (i : ℕ) : ℝ :=
  if d i then ((i : ℝ)+1) / 2^(i+1) else 0

lemma residual (d : ℕ → Bool) (n : ℕ) :
    1 - ∑ i ∈ Finset.range n, term d i =
      ((n : ℝ)+2+balance d n) / (2*2^n) := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, balance]
    cases h : d n <;> simp [term, step, h, pow_succ] <;> field_simp <;> ring

lemma positive (p : ℕ → Bool) (n : ℕ) :
    0 < 1 - ∑ i ∈ Finset.range n, term (digits p) i ∧
    1 - ∑ i ∈ Finset.range n, term (digits p) i ≤ ((n : ℝ)+1)/2^n := by
  rw [residual, ← run_eq]
  have h := abs_run p n
  have hn := orbit_le n
  have h1 : -(n : ℝ) ≤ run p n := by exact_mod_cast (show -(n : ℤ) ≤ run p n by omega)
  have h2 : (run p n : ℝ) ≤ n := by exact_mod_cast (show run p n ≤ (n : ℤ) by omega)
  constructor
  · exact div_pos (by linarith) (by positivity)
  · field_simp
    linarith

def Interior (x : ℚ) (d : ℕ → Bool) : Prop :=
  ∀ n : ℕ, 0 < (x : ℝ) - ∑ i ∈ Finset.range n, term d i ∧
    (x : ℝ) - ∑ i ∈ Finset.range n, term d i ≤ ((n : ℝ)+2)/2^n

lemma total {x : ℚ} {d : ℕ → Bool} (hdig : Interior x d) : HasSum (term d) (x : ℝ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => by unfold term; split <;> positivity) _).2
  have h : Tendsto (fun n : ℕ => ((n : ℝ)+2)/2^n) atTop (𝓝 0) := by
    simpa [add_div, div_eq_mul_inv, add_mul] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)).const_mul 2)
  have hd : Tendsto (fun n => (x : ℝ) - ∑ i ∈ Finset.range n, term d i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (hdig n).1.le) (fun n => (hdig n).2)
  simpa using hd.const_sub (x : ℝ)

lemma infinitely_many {x : ℚ} {d : ℕ → Bool} (hdig : Interior x d) : (Set.ofPred fun i => d i = true).Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  have hs : ∀ n : ℕ, N+1 ≤ n → (∑ i ∈ Finset.range n, term d i) =
      ∑ i ∈ Finset.range (N+1), term d i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have h : d k ≠ true := fun he => (Nat.not_le.mpr (show N < k from hk)) (hN he)
      rw [Finset.sum_range_succ, ih]; simp [term, h]
  have hl := tendsto_nhds_unique (total hdig).tendsto_sum_nat
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (N+1)).mono fun n hn => (hs n hn).symm))
  exact (ne_of_gt (hdig (N+1)).1) (sub_eq_zero.mpr hl)


noncomputable def enumerateDigits (d : ℕ → Bool) (k : ℕ) :=
  Nat.nth (fun i => d i = true) k + 1

lemma realize {x : ℚ} {d : ℕ → Bool} (hdig : Interior x d) : Erdos261InfiniteRepresentation x (enumerateDigits d) := by
  let e := Nat.nth (fun i => d i = true)
  have he : StrictMono e := Nat.nth_strictMono (infinitely_many hdig)
  have hsum : HasSum (term d ∘ e) (x : ℝ) := by
    refine (he.injective.hasSum_iff ?_).2 (total hdig)
    intro i hi
    have hr : Set.range e = Set.ofPred (fun i => d i = true) :=
      Nat.range_nth_of_infinite (infinitely_many hdig)
    rw [hr] at hi
    change d i ≠ true at hi
    simp [term, hi]
  have hi : Topology.IsInducing (Rat.castHom ℝ) :=
    Rat.isUniformEmbedding_coe_real.isUniformInducing.isInducing
  have hrat : HasSum (fun k => (enumerateDigits d k : ℚ) / 2 ^ enumerateDigits d k) x := by
    apply (hi.hasSum_iff _ _).1
    convert hsum using 1
    · funext k
      have hk : d (e k) = true := Nat.nth_mem_of_infinite (infinitely_many hdig) k
      simp [term, hk, show enumerateDigits d k = e k + 1 from rfl]
    · simp
  exact ⟨fun _ _ h => Nat.succ_lt_succ (he h), fun _ => Nat.succ_pos _,
    hrat.summable, hrat.tsum_eq.symm⟩

lemma lookup {x : ℚ} {d : ℕ → Bool} (hdig : Interior x d) (n : ℕ) : n+1 ∈ Set.range (enumerateDigits d) ↔ d n = true := by
  change (∃ k, Nat.nth (fun i => d i = true) k + 1 = n+1) ↔ _
  simp only [Nat.succ.injEq]
  change n ∈ Set.range (Nat.nth fun i => d i = true) ↔ _
  rw [Nat.range_nth_of_infinite (infinitely_many hdig)]
  rfl

lemma one_interior (p : ℕ → Bool) : Interior 1 (digits p) := by
  intro n
  rw [Rat.cast_one]
  exact ⟨(positive p n).1, (positive p n).2.trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

noncomputable def seq (p : ℕ → Bool) := enumerateDigits (digits p)

lemma rep (p : ℕ → Bool) : Erdos261InfiniteRepresentation 1 (seq p) :=
  realize (one_interior p)

lemma read_digit (p : ℕ → Bool) (n : ℕ) : n+1 ∈ Set.range (seq p) ↔ digits p n = true :=
  lookup (one_interior p) n

open Classical in
noncomputable def code (p : zeros → Bool) : {a | Erdos261InfiniteRepresentation 1 a} :=
  ⟨seq (fun n => if h : n ∈ zeros then p ⟨n,h⟩ else false), rep _⟩

theorem code_injective : Function.Injective code := by
  intro p q hpq
  funext n
  have h := congrArg Subtype.val hpq
  have hmem := congrArg (fun a : ℕ → ℕ => n.val+1 ∈ Set.range a) h
  simp only [code, read_digit, digit_at_zero _ _ n.property, dite_eq_left n.property] at hmem
  simpa using hmem

theorem continuum_of_returns (hz : zeros.Infinite) :
    𝔠 ≤ #{a : ℕ → ℕ | Erdos261InfiniteRepresentation 1 a} := by
  let e := hz.natEmbedding zeros
  have hinj : Function.Injective (fun f : ℕ → Bool => code (Function.extend e f (fun _ => false))) := by
    intro f g h
    have ht := code_injective h
    funext i
    simpa [e.injective.extend_apply] using congrFun ht (e i)
  simpa [Cardinal.mk_arrow, Cardinal.two_power_aleph0] using Cardinal.mk_le_of_injective hinj

abbrev Fiber := {a : ℕ → ℕ | Erdos261InfiniteRepresentation 1 a}

open Classical in
noncomputable def read (a : Fiber) (i : ℕ) : Bool := decide (i+1 ∈ Set.range a.val)

lemma read_injective : Function.Injective read := by
  intro a b hab
  apply Subtype.ext
  apply (a.property.1.range_inj_of_wellFoundedLT b.property.1).mp
  ext i
  cases i with
  | zero =>
    have h (x : Fiber) : 0 ∉ Set.range x.val := by
      rintro ⟨k,hk⟩
      have hp : 1 ≤ x.val k := x.property.2.1 k
      omega
    exact iff_of_false (h a) (h b)
  | succ i =>
    have h := congrFun hab i
    simpa [read] using h

lemma sum_read (a : Fiber) : HasSum (term (read a)) 1 := by
  let f := fun n => a.val n - 1
  have hf (n : ℕ) : f n + 1 = a.val n := Nat.sub_add_cancel (a.property.2.1 n)
  have hi : Function.Injective f := by
    intro m n h
    exact a.property.1.injective (by rw [← hf m, ← hf n, h])
  refine (hi.hasSum_iff ?_).1 ?_
  · intro i h
    have hn : i+1 ∉ Set.range a.val := by
      rintro ⟨k,hk⟩
      exact h ⟨k, Nat.succ.inj ((hf k).trans hk)⟩
    simp [term, read, hn]
  · have hs : HasSum (fun n => (a.val n : ℚ) / 2^a.val n) 1 :=
      a.property.2.2.2.symm ▸ a.property.2.2.1.hasSum
    have hc : Topology.IsInducing (Rat.castHom ℝ) :=
      Rat.isUniformEmbedding_coe_real.isUniformInducing.isInducing
    convert (hc.hasSum_iff _ _).2 hs using 1
    · funext i
      have ht : read a (f i) = true := by simp [read, hf]
      simp only [Function.comp_apply, term, ht, ite_true, hf]
      rw [← Nat.cast_add_one, hf]
      simp
    · simp

lemma lower (d : ℕ → Bool) (hs : HasSum (term d) 1) (n : ℕ) :
    -((n : ℤ)+2) ≤ balance d n := by
  have h := hs.summable.sum_le_tsum (Finset.range n) (fun i _ => by unfold term; split <;> positivity)
  rw [hs.tsum_eq] at h
  have hd := sub_nonneg.mpr h
  rw [residual] at hd
  have ht := (le_div_iff₀ (by positivity : 0 < 2*(2:ℝ)^n)).mp hd
  exact_mod_cast (show -((n : ℝ)+2) ≤ balance d n by linarith)

noncomputable def weight (n : ℕ) : ℝ := ((n : ℝ)+1) / 2^(n+1)

lemma all_sum : HasSum weight 2 := by
    have h : HasSum (fun n : ℕ => (n : ℝ)/2^n) 2 := by
      have hh := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2 : ℝ)) (by norm_num)
      rw [show (1/2 : ℝ) / (1 - 1/2)^2 = 2 by norm_num] at hh
      simpa [div_eq_mul_inv, inv_pow] using hh
    change HasSum (fun n : ℕ => ((n : ℝ)+1) / 2^(n+1)) 2
    simpa using (hasSum_nat_add_iff' 1).2 h

lemma bounded (d : ℕ → Bool) (hs : HasSum (term d) 1) (n : ℕ) :
    (balance d n).natAbs ≤ n+2 := by
  let c : ℕ → Bool := fun i => !(d i)
  have hc : HasSum (term c) 1 := by
    convert all_sum.sub hs using 1
    · funext i
      cases h : d i <;> simp [term, c, h, weight]
    · norm_num
  have hb : balance c n = -balance d n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [balance, balance, ih]
      cases h : d k <;> simp [step, c, h] <;> omega
  have h1 := lower d hs n
  have h2 := lower c hc n
  omega

lemma after_edge (d : ℕ → Bool) (k : ℕ) (hk : k+2 ≤ (balance d k).natAbs) :
    ∀ n ≥ k, n+2 ≤ (balance d n).natAbs := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hk
  | succ i _ ih => rw [balance, step]; split <;> omega

lemma strict_fold (d : ℕ → Bool) (hs : ∀ n, (balance d n).natAbs < n+2) (n : ℕ) :
    (balance d n).natAbs = orbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := hs (n+1)
    rw [balance, step] at ht
    rw [orbit, ← ih, balance, step]
    split_ifs at * <;> omega

lemma eventually_forced (hz : zeros.Finite) (d : ℕ → Bool) (hs : HasSum (term d) 1) :
    ∃ k, ∀ n ≥ k, d n = decide (0 < balance d n) := by
  by_cases h : ∃ k, k+2 ≤ (balance d k).natAbs
  · obtain ⟨k,hk⟩ := h
    refine ⟨k, fun n hn => ?_⟩
    have he := after_edge d k hk n hn
    have hb := bounded d hs (n+1)
    rw [balance, step] at hb
    cases hd : d n <;> simp [hd] at hb ⊢ <;> omega
  · push Not at h
    obtain ⟨m,hm⟩ := hz.bddAbove
    refine ⟨m+1, fun n hn => ?_⟩
    have he : orbit n ≠ 0 := fun he => (Nat.not_le.mpr (show m < n from hn)) (hm he)
    have hh := strict_fold d h n
    have hb := h (n+1)
    rw [balance, step] at hb
    cases hd : d n <;> simp [hd] at hb ⊢ <;> omega


theorem countable_of_finite (hz : zeros.Finite) : Countable Fiber := by
  choose k hk using fun a : Fiber => eventually_forced hz (read a) (sum_read a)
  let key := fun a : Fiber => (k a, (Finset.range (k a)).filter (fun i => read a i = true))
  have hi : Function.Injective key := by
    intro a b hab
    obtain ⟨hn,hs⟩ := Prod.mk.inj hab
    apply read_injective
    have he (n : ℕ) (h : balance (read a) n = balance (read b) n) :
        read a n = read b n := by
      by_cases ht : n < k a
      · have hm := Finset.ext_iff.mp hs n
        simpa [ht, show n < k b from hn ▸ ht] using hm
      · rw [hk a n (by omega), hk b n (by omega), h]
    funext n
    apply he
    induction n with
    | zero => rfl
    | succ n ih => rw [balance, balance, ih, he n ih]
  exact hi.countable

theorem continuum_iff : 𝔠 ≤ #Fiber ↔ zeros.Infinite := by
  constructor
  · intro h hf
    have := countable_of_finite hf
    exact Cardinal.aleph0_lt_continuum.not_ge (h.trans Cardinal.mk_le_aleph0)
  · exact continuum_of_returns

theorem reduction (hz : zeros.Infinite) : ∃ x : ℚ,
    𝔠 ≤ #{a : ℕ → ℕ | Erdos261InfiniteRepresentation x a} :=
  ⟨1, continuum_of_returns hz⟩

theorem finite_lower {k : ℕ} (e : Fin k ↪ zeros) : (2 : Cardinal)^k ≤ #Fiber := by
  have hi : Function.Injective (fun f : Fin k → Bool => code (Function.extend e f (fun _ => false))) := by
    intro f g h
    have ht := code_injective h
    funext i
    simpa [e.injective.extend_apply] using congrFun ht (e i)
  simpa [Cardinal.mk_fintype] using Cardinal.mk_le_of_injective hi

def advance (n z : ℕ) : ℕ → ℕ
  | 0 => z
  | t+1 =>
    let x := 2 * advance n z t
    (x - (n+t+1)) + ((n+t+1) - x)

lemma extend_zero {n : ℕ} (h : orbit n = 0) (t : ℕ) :
    orbit (n+t) = advance n 0 t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [← Nat.add_assoc, orbit, ih, advance]
    simp only [Nat.cast_add]
    omega

def times : Fin 11 → ℕ :=
  ![0, 2, 78, 234, 430, 1502, 2942, 6058, 6618, 18910, 54222]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
lemma times_mem (i : Fin 11) : times i ∈ zeros := by
  have hc : ∀ j : Fin 11, advance 0 0 (times j) = 0 := by decide +kernel
  change orbit (times i) = 0
  simpa using (extend_zero (n := 0) rfl (times i)).trans (hc i)

theorem lower2048 : (2048 : Cardinal) ≤ #Fiber := by
  have h : ∀ i j, times i = times j → i = j := by decide +kernel
  let e : Fin 11 ↪ zeros := ⟨fun i => ⟨times i, times_mem i⟩,
    fun {i j} hij => h i j (congrArg Subtype.val hij)⟩
  have hl := finite_lower e
  norm_num at hl
  exact hl

theorem q9_escape (a : ℕ) (ha : 3 ≤ a) :
    let z := 3*a+2
    9 < z ∧ z < 9*(a+2) ∧ z % 9 ≠ 0 ∧
      (2*(z : ℤ)-9*((a : ℤ)+1)).natAbs = 3*(a+1)+2 := by
  dsimp
  omega

lemma finite_fold (d : ℕ → Bool) (n : ℕ) (h : balance d n = 0) : orbit n = 0 := by
  have he (k : ℕ) (hk : k ≤ n) : (balance d k).natAbs < k+2 := by
    by_contra! hbad
    have := after_edge d k hbad n hk
    omega
  suffices hh : ∀ i ≤ n, (balance d i).natAbs = orbit i by
    simpa [h] using (hh n le_rfl).symm
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have ht := he _ hi
    rw [balance, step] at ht
    rw [orbit, ← ih (by omega), balance, step]
    split_ifs at * <;> omega

lemma tail_formula (n : ℕ) :
    2 - ∑ i ∈ Finset.range n, weight i = ((n : ℝ)+2)/2^n := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, weight]
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem zero_iff_partition (n : ℕ) :
    orbit n = 0 ↔ ∃ d : ℕ → Bool,
      2 * ∑ i ∈ Finset.range n, term d i = ∑ i ∈ Finset.range n, weight i := by
  have hc (d : ℕ → Bool) :
      2 * ∑ i ∈ Finset.range n, term d i = ∑ i ∈ Finset.range n, weight i ↔
      balance d n = 0 := by
    have h := residual d n
    have t := tail_formula n
    field_simp at h t
    constructor
    · intro he
      have hh : (balance d n : ℝ) = 0 := by linear_combination -h + t - (2:ℝ)^n * he
      exact_mod_cast hh
    · intro he
      rw [he, Int.cast_zero] at h
      apply mul_left_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)
      linear_combination -h + t
  constructor
  · intro hn
    refine ⟨digits (fun _ => false), (hc _).2 ?_⟩
    rw [← run_eq]
    have := abs_run (fun _ => false) n
    omega
  · rintro ⟨d,hd⟩
    exact finite_fold d n ((hc d).1 hd)

lemma loss_bound {x : ℝ} {d e : ℕ → Bool} (hd : HasSum (term d) x)
    (he : HasSum (term e) x) {n : ℕ} (same : ∀ i < n, d i = e i)
    (hn : d n = true) (hn' : e n = false) {p : ℕ} (hp : 0 < p)
    (hl : d (n+p) = true ∨ e (n+p) = false) : n+p+1 ≤ 2^(p+1) := by
  let cost := fun i => weight i - term e i + term d i
  have hs : HasSum cost 2 := by
    simpa [cost, Pi.add_def, Pi.sub_def] using (all_sum.sub he).add hd
  have hnneg (i) : 0 ≤ cost i := by
    unfold cost weight term
    cases e i <;> cases d i <;> simp <;> positivity
  have hsum : ∑ i ∈ Finset.range n, cost i = ∑ i ∈ Finset.range n, weight i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [cost, term, same i (Finset.mem_range.mp hi)]
  have hstart : cost n = 2 * weight n := by simp [cost, term, hn, hn', weight]; ring
  have hcost : weight (n+p) ≤ cost (n+p) := by
    unfold cost weight term
    cases h1 : d (n+p) <;> cases h2 : e (n+p) <;> simp [h1,h2] at hl ⊢; positivity
  have hu := hs.summable.sum_le_tsum (insert (n+p) (Finset.range (n+1))) (fun i _ => hnneg i)
  rw [hs.tsum_eq, Finset.sum_insert (by simp; omega), Finset.sum_range_succ, hsum, hstart] at hu
  have ht : weight (n+p) ≤ 2/2^(n+1) := by
    have h := tail_formula n
    unfold weight at hu h hcost ⊢
    rw [pow_succ (2 : ℝ) n] at hu ⊢
    have hw : ((n : ℝ)+2) / 2^n - 2*(((n:ℝ)+1)/(2^n*2)) = 2/(2^n*2) := by
      field_simp
      ring
    linarith
  unfold weight at ht
  rw [show n+p+1 = n+1+p by omega, pow_add] at ht
  push_cast at ht
  field_simp at ht
  rw [pow_succ]
  exact_mod_cast ht


theorem periodic_isolation {x : ℝ} {d e : ℕ → Bool} (hd : HasSum (term d) x)
    (he : HasSum (term e) x) {p m : ℕ} (hp : 0 < p) (per : ∀ i ≥ m, d (i+p) = d i)
    (same : ∀ i < max m (2^(p+1)), d i = e i) : d = e := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < max m (2^(p+1))
    · exact same n h
    have hr := per n (by omega)
    cases h1 : d n <;> cases h2 : e n
    · rfl
    · have hle := loss_bound he hd (fun i hi => (ih i hi).symm) h2 h1 hp (.inr (hr.trans h1))
      omega
    · have hle := loss_bound hd he ih h1 h2 hp (.inl (hr.trans h1))
      omega
    · rfl

end Fold
end Erdos261
