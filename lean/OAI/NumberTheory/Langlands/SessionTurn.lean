module

public import OAI.NumberTheory.Langlands.Panel.Session.SessionEval
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Panel.PanelBasic

/-!
# Working with turns in macroscopic sessions
-/

public section

open Filter
namespace OAI.NumberTheory.Langlands

namespace CutSeq.Ray

open Langlands

variable {τ : Type*} {U : UFrame τ} {X Y : CutSeq U} {r s : X.Ray Y}

theorem Sound.eq (hr : r.Sound) (hs : s.Sound)
    (h : ∀ x : ∀ i, X.L i, Y.lim (fun i => r.atIndex i (x i)) =
      Y.lim (fun i => s.atIndex i (x i)))
    (z : Score2 X.lat) :
    r z = s z := by
  ext t
  rw [hr.ge, hs.ge]
  obtain ⟨a, ha⟩ := X.lim_surjective (z.ge t)
  rw [← ha, hr.cut_lim, hs.cut_lim, h]

theorem Sound.congr (hr : r.Sound) (hs : s.Sound)
    (h : ∀ᶠ i in U.f, r.atIndex i = s.atIndex i)
    (z : Score2 X.lat) :
    r z = s z :=
  hr.eq hs (fun _ => Y.lim.congr (h.mono fun _ hi => congrFun hi _)) z

theorem Rigid.add (hr : r.Rigid) (x y : Score2 X.lat) :
    r (coneAdd x y) = coneAdd (r x) (r y) :=
  hr.isometry.coneAdd hr.zero ..

theorem Rigid.pair (hr : r.Rigid) (x y : Score2 X.lat) :
    pairing (r x) (r y) = pairing x y :=
  hr.isometry.pairing hr.zero ..

end CutSeq.Ray

namespace Panel.Session

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} (S : Session U Ω)
  [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [Moves]
  {ι κ : τ → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)]
  {L L' : S.Layouts ι} {M : S.Layouts κ} {f : ∀ i, ι i → κ i}

/-! ## Group laws -/

section
variable {e d : ∀ i, Equiv.Perm (Ω i)}

theorem gate_inv (e : ∀ i, Equiv.Perm (Ω i)) (z) :
    S.gate e⁻¹ (S.gate e z) = z := by
  rw [← S.ops.gate_mul, mul_inv_cancel, S.ops.gate_one]

theorem gate_surj (e : ∀ i, Equiv.Perm (Ω i)) :
    Function.Surjective (S.gate e) :=
  fun z => ⟨S.gate e⁻¹ z, by rw [← S.ops.gate_mul, inv_mul_cancel, S.ops.gate_one]⟩

theorem gate_congr (h : ∀ᶠ i in U.f, e i = d i) (z) :
    S.gate e z = S.gate d z :=
  (S.ops.gate e).toSound.congr (S.ops.gate d).toSound
    (h.mono fun _ hi => by simp [gate, hi]) z

end

theorem turn_one (hL : S.Clean L) (z) :
    S.turn L 1 z = z :=
  (S.ops.turn_const hL 1 z).trans (S.ops.gate_one z)

theorem turn_inv (hL : S.Clean L) (e) (z) :
    S.turn L e⁻¹ (S.turn L e z) = z := by
  rw [← S.ops.turn_mul hL, mul_inv_cancel, S.turn_one hL]

theorem turn_surj (hL : S.Clean L) (e) :
    Function.Surjective (S.turn L e) :=
  fun z => ⟨S.turn L e⁻¹ z, by rw [← S.ops.turn_mul hL, inv_mul_cancel, S.turn_one hL]⟩

theorem turn_congr (hL : S.Clean L) {e d : ∀ i, ι i → Equiv.Perm (Ω i)}
    (h : ∀ᶠ i in U.f, e i = d i) (z) :
    S.turn L e z = S.turn L d z :=
  (S.ops.turn hL e).toSound.congr (S.ops.turn hL d).toSound
    (h.mono fun _ hi => by simp [turn, hi]) z

/-! ## Split flags -/

theorem split_zero (hL : S.Clean L) : S.SplitScore L 0 :=
  (S.ops.splitCone hL).zero_mem

namespace SplitScore

variable {S} {x y : S.Flag}

theorem add (hx : S.SplitScore L x) (hy : S.SplitScore L y) (hL : S.Clean L) :
    S.SplitScore L (coneAdd x y) :=
  (S.ops.splitCone hL).add_mem hx hy

theorem dilate_mem (hx : S.SplitScore L x) (hL : S.Clean L) (a : ℝ) :
    S.SplitScore L (dilate a x) :=
  (S.ops.splitCone hL).dilate_mem a hx

theorem gate (hx : S.SplitScore L x) (hL : S.Clean L) (e) :
    S.SplitScore L (S.gate e x) := by
  rw [← S.ops.turn_const hL]
  exact S.ops.split_turn hL _ hx

theorem refines (hx : S.SplitScore L x) (hL : S.Clean L) (h : S.Refines L M f) :
    S.SplitScore M x :=
  S.ops.split_refines hL (h.clean hL) h hx

end SplitScore

theorem split_aligns (hL : S.Clean L) (h : S.Aligns L L') {x} :
    S.SplitScore L x ↔ S.SplitScore L' x :=
  ⟨fun hx => hx.refines hL h.refines, fun hx => hx.refines (h.clean hL) h.symm.refines⟩

theorem turn_aligns (hL : S.Clean L) (h : S.Aligns L L') (e z) :
    S.turn L e z = S.turn L' e z :=
  S.ops.turn_refines hL (h.clean hL) h.refines e z

/-! ## Evaluations -/

theorem turn_refines_eval (hL : S.Clean L) (h : S.Refines L M f)
    {x} (hx : S.Calm x) (e) :
    S.turn M e (S.eval L x) = S.eval L (fun i j => (x i j).comap (e i (f i j))) := by
  rw [← S.ops.turn_refines hL (h.clean hL) h, S.ops.turn_eval hL hx]
  rfl

theorem gate_eval (hL : S.Clean L) {x} (hx : S.Calm x) (e) :
    S.gate e (S.eval L x) = S.eval L (fun i j => (x i j).comap (e i)) := by
  rw [← S.ops.turn_const hL]
  exact S.ops.turn_eval hL hx _

variable [API]

theorem gate_book {u} (hu : S.Mild u) (e) :
    S.gate e (S.book u) = S.book (fun i => (u i).comap (e i)) := by
  rw [← S.eval_triv hu, ← S.eval_triv (hu.comap e)]
  exact S.gate_eval S.clean_triv hu.calm _

theorem split_book (hL : S.Clean L) {u} (hu : S.Mild u) :
    S.SplitScore L (S.book u) := by
  rw [← S.spec.eval_book hL hu]
  exact S.ops.split_eval hL hu.calm

theorem turn_book (hL : S.Clean L) {u} (hu : S.Mild u) (e) :
    S.turn L e (S.book u) = S.eval L (fun i j => (u i).comap (e i j)) := by
  rw [← S.spec.eval_book hL hu]
  exact S.ops.turn_eval hL hu.calm _

/-! ## Conveyance with alignments -/

theorem convey_aligns {Y : ∀ i, S.C i} (hY : S.Suitable Y)
    {R : ∀ i, RelA (S.X i) (Y i)} (hr : S.Good R)
    (hL : S.Clean L) {N : (S.focus Y hY).Layouts ι}
    (h : (S.focus Y hY).Aligns (fun i => (L i).post (R i)) N) :
    S.Tracks (S.focus Y hY) (S.convey hY R) L N :=
  let k := S.ops.convey_post hY hr hL
  let T := S.focus Y hY
  let h₁ := hL.post hr hY
  ⟨fun hx => (k.eval hx).trans (T.eval_aligns h₁ h hx),
   fun _ _ => (k.turn ..).trans (T.turn_aligns h₁ h ..),
   fun hx => (T.split_aligns h₁ h).mp (k.split hx)⟩

end Panel.Session

/-! ## More on conveyance -/

namespace Panel.Session

open _root_.Filter Topology
open scoped Ac

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} (S : Session U Ω)
  {Y Z : ∀ i, S.C i}
  {R R' : ∀ i, RelA (S.X i) (Y i)}
  {Q : ∀ i, RelA (Y i) (Z i)}

variable {S} in
theorem Good.flip (h : S.Good R) (hY : S.Suitable Y) :
    (S.focus Y hY).Good (fun i => (R i).flip) := by
  unfold Good at *
  simp_rw [RelA.defect_flip]
  exact h

variable {S} in
theorem Good.seq (h : S.Good R) {hY : S.Suitable Y} (h' : (S.focus Y hY).Good Q) :
    S.Good (fun i => R i ≫ᵣ Q i) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using Tendsto.add h h') (fun _ => RelA.defect_nonneg ..)
    (fun _ => RelA.defect_seq ..)

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [Moves]

theorem convey_flip (hY : S.Suitable Y) (h : S.Good R) (x) :
    (S.focus Y hY).convey (Y := S.X) S.size (fun i => (R i).flip) (S.convey hY R x) = x := by
  let f := S.ops.convey hY h
  let g := (S.focus Y hY).ops.convey (Y := S.X) S.size (h.flip hY)
  ext t
  rw [g.ge, f.ge]
  obtain ⟨a, ha⟩ := S.cuts.lim_surjective (x.ge t)
  rw [← ha, f.cut_lim, g.cut_lim]
  apply S.cuts.lim.eq_iff.mpr
  simp only [Pi.one_apply, one_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => rdist_nonneg ..) (fun i => ?_)
  change dist (((S.P i).J.relMap (R i).flip).push (((S.P i).J.relMap (R i)).push (a i))) _ ≤ _
  rw [AF.relMap_flip, Sb.dist_eq, ← (S.P i).scales_J.defect_eq]
  exact RelA.sbDist_pull_push ..

theorem convey_surj (hY : S.Suitable Y) (h : S.Good R) :
    Function.Surjective (S.convey hY R) :=
  fun x => ⟨_, (S.focus Y hY).convey_flip (Y := S.X) S.size (h.flip hY) x⟩

theorem convey_seq (hY : S.Suitable Y) (hZ : S.Suitable Z)
    (h : S.Good R) (h' : (S.focus Y hY).Good Q) (x) :
    S.convey hZ (fun i => R i ≫ᵣ Q i) x = (S.focus Y hY).convey hZ Q (S.convey hY R x) := by
  let f := S.ops.convey hY h
  let g := (S.focus Y hY).ops.convey hZ h'
  let k := S.ops.convey hZ (h.seq h')
  ext t
  rw [k.ge, g.ge, f.ge]
  obtain ⟨a, ha⟩ := S.cuts.lim_surjective (x.ge t)
  rw [← ha, f.cut_lim, g.cut_lim, k.cut_lim]
  apply (S.focus Z hZ).cuts.lim.congr
  exact .of_forall fun i => by
    dsimp [convey]
    rw [(S.P i).exactJ.relMap_seq, RelA.seq_push]

theorem convey_eq (hY : S.Suitable Y) (h : S.Good R) (h' : S.Good R')
    (hd : Tendsto (fun i => (R i).dist₁ (len _) (R' i)) U.f (𝓝 0)) (x) :
    S.convey hY R x = S.convey hY R' x := by
  refine (S.ops.convey hY h).toSound.eq (S.ops.convey hY h').toSound (fun a => ?_) _
  apply (S.focus Y hY).cuts.lim.eq_iff.mpr
  simp only [Pi.one_apply, one_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => rdist_nonneg ..) (fun i => ?_)
  change dist (((S.P i).J.relMap (R i)).push (a i)) _ ≤ _
  rw [Sb.dist_eq, ← (S.P i).scales_J.dist₁_eq]
  exact RelA.sbDist_push_left ..

end Panel.Session
end OAI.NumberTheory.Langlands
