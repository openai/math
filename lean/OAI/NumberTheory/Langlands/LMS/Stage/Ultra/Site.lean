module

public import OAI.NumberTheory.Langlands.LMS.Stage.StageUltra
public import OAI.NumberTheory.Langlands.LMS.Stage
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.LMS.Solar.SunBridge
import OAI.NumberTheory.Langlands.LMS.LimitSolar

/-!
# Specialization and height through relaxed stage ultralimits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.Ultra
open EN Filter Topology

variable {I : Type} {u : Ultrafilter I}
  {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{0}} [Tensor D] [Rows D] {V : Type} {n : V → ℝ}
  {R : Row.Limit u C D} {Ss : ∀ i, Stage (C i) n} {T : Stage D n}
  (L : Ultra R Ss T) {A : Row D} {a} {ha : R.Rep a A}

abbrev site : (p : RefSite V) → VLimit R (fun i => (Ss i).sys p) (T.sys p)
  | .gen => L.gen
  | .loc v => L.loc v

lemma sun_rep (p) {xs x} (hx : (L.gen.row ha).Rep xs x) :
    ((L.site p).row ha).Rep (fun i => (Ss i).sun p (xs i)) (T.sun p x) := by
  cases p
  · exact hx
  · exact L.solar _ hx

lemma sun_strong (p) {xs x} (hx : (L.gen.row ha).Strong xs x) :
    ((L.site p).row ha).Strong (fun i => (Ss i).sun p (xs i)) (T.sun p x) :=
  (L.sun_rep p hx.rep).strong_iff.mpr (by
    simp_rw [(T.sun p).dist_zero, fun i => ((Ss i).sun p).dist_zero (xs i)]
    exact hx.rep.strong_iff.mp hx)


lemma tendsto_J [JTheory.{0}] (p) {xs x} (hx : (L.gen.row ha).Strong xs x)
    {zs z} (hz : ((L.site p).row ha).Rep zs z) :
    Tendsto (fun i => (Ss i).J p (xs i) (zs i)) u (𝓝 (T.J p x z)) := by
  unfold J
  simp_rw [Solar.sunMap_J]
  exact tendsto_J_of_strong (L.gen.row ha) ((L.site p).row ha) _ _
    (fun _ _ => L.sun_strong p) hx hz

lemma h_support {xs x} (hx : (L.gen.row ha).Rep xs x) :
    ∃ b, Tendsto (fun i => (Ss i).ht.h (xs i)) u (𝓝 b) ∧ T.ht.h x ≤ b := by
  let f i := (Ss i).ht.d (xs i)
  have hd : Tendsto f u (𝓝 (u.map f).lim) := (u.map f).le_nhds_lim
  exact ⟨_, hd.neg, EReal.neg_le_neg_iff.mpr (L.d hx hd)⟩

lemma h_le {xs x} (hx : (L.gen.row ha).Rep xs x) {b}
    (hb : ∀ᶠ i in u, (Ss i).ht.h (xs i) ≤ b) :
    T.ht.h x ≤ b := by
  obtain ⟨d, hd, hle⟩ := L.h_support hx
  exact hle.trans (le_of_tendsto hd hb)

end OAI.NumberTheory.Langlands.LMS.Stage.Ultra
