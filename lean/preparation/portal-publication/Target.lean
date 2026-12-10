import Mathlib

/-- A bond is oriented from the left column to the right column. -/
def hardin229538Adjacent {n : ℕ} (p q : Fin 5 × Fin n) : Prop :=
  q.2.val = p.2.val + 1 ∧ p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1

/-- Row pairs for the bonds between two successive columns. -/
def hardin229538Edges : Finset (Fin 5 × Fin 5) :=
  letI : DecidablePred (fun e : Fin 5 × Fin 5 =>
      @hardin229538Adjacent 2 (e.1, 0) (e.2, 1)) :=
    fun _ => by unfold hardin229538Adjacent; infer_instance
  Finset.univ.filter fun e => @hardin229538Adjacent 2 (e.1, 0) (e.2, 1)

def hardin229538BondDefects {q k : ℕ}
    (E : Finset (Fin k × Fin k)) (r t : Fin k → Fin q) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def hardin229538TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    (Fin k → Fin q) → List (Fin k → Fin q) → ℕ
  | _, [] => 0
  | r, t :: ts =>
      hardin229538BondDefects V r t + hardin229538BondDefects H t t +
        hardin229538TailDefects H V t ts

def hardin229538Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Fin k → Fin q) → ℕ
  | [] => 0
  | r :: rs => hardin229538BondDefects H r r + hardin229538TailDefects H V r rs

/-- Every smaller colour must already have appeared. -/
def hardin229538Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

/-- Sweep columns to count bonds and use row-major order to name colours. -/
def hardin229538Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 5 × Fin n → Fin 3 =>
      @hardin229538Canonical (Fin 5 × Fin n)
        (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold hardin229538Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 5 × Fin n → Fin 3 =>
    hardin229538Defects ∅ hardin229538Edges (List.ofFn fun j i => A (i, j)) = 1 ∧
    (@hardin229538Canonical (Fin 5 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- Hardin's recurrence at widths of at least 23. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (hardin229538Count (n + 23) : ℤ) = 12 * (hardin229538Count (n + 22) : ℤ) + 26 * (hardin229538Count (n + 21) : ℤ) - 566 * (hardin229538Count (n + 20) : ℤ) -
      123 * (hardin229538Count (n + 19) : ℤ) + 8804 * (hardin229538Count (n + 18) : ℤ) - 4121 * (hardin229538Count (n + 17) : ℤ) -
      59620 * (hardin229538Count (n + 16) : ℤ) + 55115 * (hardin229538Count (n + 15) : ℤ) + 183692 * (hardin229538Count (n + 14) : ℤ) -
      256127 * (hardin229538Count (n + 13) : ℤ) - 211910 * (hardin229538Count (n + 12) : ℤ) + 498819 * (hardin229538Count (n + 11) : ℤ) -
      48036 * (hardin229538Count (n + 10) : ℤ) - 371692 * (hardin229538Count (n + 9) : ℤ) + 214008 * (hardin229538Count (n + 8) : ℤ) +
      43848 * (hardin229538Count (n + 7) : ℤ) - 64656 * (hardin229538Count (n + 6) : ℤ) + 8640 * (hardin229538Count (n + 5) : ℤ) +
      5184 * (hardin229538Count (n + 4) : ℤ) - 1296 * (hardin229538Count (n + 3) : ℤ)
