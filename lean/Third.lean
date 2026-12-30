import Fold261

open scoped Cardinal
open Classical

namespace Erdos261.Third
open Fold

def move (a : ℕ) (z : ℤ) (b : Bool) : ℤ :=
  if b then 2*z - 3*((a : ℤ)+1) else 2*z + 3*((a : ℤ)+1)

def forced (a u : ℕ) : ℕ → ℕ
  | 0 => u
  | t+1 => (2 * (forced a u t : ℤ) - 3*((a : ℤ)+t+1)).natAbs

def Active (S : Set ℕ) (a : ℕ) (z : ℤ) := a ∈ S ∧ z.natAbs < 3

def Closed (S : Set ℕ) : Prop :=
  0 ∈ S ∧ ∀ a ∈ S, ∀ z : ℤ, z.natAbs < 3 → z % 3 ≠ 0 → z % 2 = (a : ℤ) % 2 →
    ∀ b : Bool, ∃ t, a+1+t ∈ S ∧ forced (a+1) (move a z b).natAbs t < 3

noncomputable section

variable (S : Set ℕ) (p : ℕ → Bool)

def chooseBit (a : ℕ) (z : ℤ) (k : ℕ) : Bool :=
  if Active S a z then p k else decide (0 < z)

def state : ℕ → ℤ × ℕ
  | 0 => (-2, 0)
  | a+1 =>
    let r := state a
    (move a r.1 (chooseBit S p a r.1 r.2), if Active S a r.1 then r.2+1 else r.2)

def signed (a : ℕ) := (state S p a).1
def used (a : ℕ) := (state S p a).2
def output (a : ℕ) := chooseBit S p a (signed S p a) (used S p a)

lemma signed_next (a : ℕ) :
    signed S p (a+1) = move a (signed S p a) (output S p a) := rfl

lemma used_next (a : ℕ) : used S p (a+1) =
    if Active S a (signed S p a) then used S p a + 1 else used S p a := rfl

theorem admissible (a : ℕ) :
    let z := signed S p a
    z.natAbs < 3*(a+2) ∧ z%3 ≠ 0 ∧ z%2 = (a : ℤ)%2 := by
  induction a with
  | zero => simp [signed, state]
  | succ a ih =>
    dsimp only at ih ⊢
    rw [signed_next, move, output, chooseBit]
    by_cases h : Active S a (signed S p a)
    · rw [ite_eq_left h]
      have := h.2
      split <;> omega
    · simp only [ite_eq_right h, decide_eq_true_eq]
      split <;> omega

lemma balance_eq (a : ℕ) :
    signed S p a = 3 * balance (output S p) a - 2*2^a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [signed_next, move, ih, balance, step, pow_succ]
    split <;> ring

lemma interior : Interior (2/3) (output S p) := by
  intro a
  have hb := (admissible S p a).1
  have h1 : -(3*((a : ℝ)+2)) < signed S p a := by
    exact_mod_cast (show -(3*((a : ℤ)+2)) < signed S p a by omega)
  have h2 : (signed S p a : ℝ) < 3*((a : ℝ)+2) := by
    exact_mod_cast (show signed S p a < 3*((a : ℤ)+2) by omega)
  rw [balance_eq] at h1 h2
  push_cast at h1 h2 ⊢
  have h := residual (output S p) a
  field_simp at h ⊢
  constructor
  · apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (2:ℝ)^a)
    linarith
  · linarith

lemma next_active (hc : Closed S) (a : ℕ) (ha : Active S a (signed S p a)) :
    ∃ t, Active S (a+1+t) (signed S p (a+1+t)) := by
  obtain ⟨_,h3,h2⟩ := admissible S p a
  obtain ⟨t,ht,hu⟩ := hc.2 a ha.1 _ ha.2 h3 h2 (output S p a)
  rw [← signed_next] at hu
  by_contra! h
  have hh (i : ℕ) : (signed S p (a+1+i)).natAbs =
      forced (a+1) (signed S p (a+1)).natAbs i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← Nat.add_assoc, signed_next, forced, ← ih, move, output, chooseBit, ite_eq_right (h i)]
      simp only [decide_eq_true_eq, Nat.cast_add]
      split <;> omega
  exact h t ⟨ht, (hh t).trans_lt hu⟩

lemma all_bits (hc : Closed S) (k : ℕ) :
    ∃ a, Active S a (signed S p a) ∧ used S p a = k := by
  induction k with
  | zero => exact ⟨0, ⟨hc.1, by change (-2 : ℤ).natAbs < 3; decide⟩, rfl⟩
  | succ k ih =>
    obtain ⟨a,ha,hk⟩ := ih
    have hex := next_active S p hc a ha
    refine ⟨a+1+Nat.find hex, Nat.find_spec hex, ?_⟩
    suffices h : ∀ i ≤ Nat.find hex, used S p (a+1+i) = k+1 from h _ le_rfl
    intro i hi
    induction i with
    | zero => rw [Nat.add_zero, used_next, ite_eq_left ha, hk]
    | succ i ih =>
      rw [← Nat.add_assoc, used_next, ite_eq_right (Nat.find_min hex hi), ih (by omega)]


theorem output_injective (hc : Closed S) : Function.Injective (output S) := by
  intro p q he
  have hz (a : ℕ) : signed S p a = signed S q a := by rw [balance_eq, balance_eq, he]
  have hu (a : ℕ) : used S p a = used S q a := by
    induction a with
    | zero => rfl
    | succ i ih => rw [used_next, used_next, hz, ih]
  funext k
  obtain ⟨a,ha,hk⟩ := all_bits S p hc k
  have hh := congrFun he a
  simp only [output, chooseBit, ← hz, ← hu, ite_eq_left ha, hk] at hh
  exact hh

def encode : {a : ℕ → ℕ | Erdos261InfiniteRepresentation (2/3) a} :=
  ⟨enumerateDigits (output S p), realize (interior S p)⟩

theorem encode_injective (hc : Closed S) : Function.Injective (encode S) := by
  intro p q h
  apply output_injective S hc
  funext i
  have hh := congrArg (fun r : ℕ → ℕ => i+1 ∈ Set.range r) (congrArg Subtype.val h)
  simp only [encode, lookup (interior S p), lookup (interior S q)] at hh
  simpa using hh

theorem conditional (hc : Closed S) :
    𝔠 ≤ #{a : ℕ → ℕ | Erdos261InfiniteRepresentation (2/3) a} := by
  simpa [Cardinal.mk_arrow, Cardinal.two_power_aleph0] using
    Cardinal.mk_le_of_injective (encode_injective S hc)

end
end Erdos261.Third
