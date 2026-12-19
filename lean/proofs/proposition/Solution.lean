-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip

open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip
  (a canonicalCount edges result)

private theorem hardin229538Edges_eq : hardin229538Edges = edges := by
  apply Finset.ext
  intro e
  simp only [hardin229538Edges, edges, hardin229538Adjacent,
    HardinA233178Literal.Edges]

private theorem hardin229538TailDefects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (r : Fin k → Fin q) (rs : List (Fin k → Fin q)) :
    hardin229538TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [hardin229538TailDefects, DefectTransfer.tailDefects, hardin229538BondDefects,
      DefectTransfer.bondDefects, ih t]

private theorem hardin229538Defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rs : List (Fin k → Fin q)) :
    hardin229538Defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [hardin229538Defects, DefectTransfer.defects, hardin229538BondDefects,
      DefectTransfer.bondDefects, hardin229538TailDefects_eq]

private theorem hardin229538Count_eq (n : ℕ) : hardin229538Count n = a n := by
  unfold hardin229538Count a canonicalCount
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [hardin229538Defects_eq, hardin229538Edges_eq,
    hardin229538Canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardin229538Count_eq] using result n
