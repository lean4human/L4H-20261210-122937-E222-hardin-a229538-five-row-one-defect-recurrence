-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a.HardinA229538Strip (a canonicalCount result)

private theorem hardin229538Count_eq (n : ℕ) : hardin229538Count n = a n := by
  unfold hardin229538Count a canonicalCount
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardin229538Count_eq] using result n
