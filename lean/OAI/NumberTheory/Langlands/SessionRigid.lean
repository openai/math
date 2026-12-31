module

public import OAI.NumberTheory.Langlands.SessionRay
import OAI.NumberTheory.Langlands.RelA.Conveys
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.Panel.PanelBasic
import OAI.NumberTheory.Langlands.GradeRank
import OAI.NumberTheory.Langlands.Grading.GradeMono

/-! Soundness and rigidity of session movements. -/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands

variable {τ : Type} {U : UFrame τ}

namespace CutSeq
variable {C : τ → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]

/-- Objects with bounded length. -/
def Cheap (U : UFrame τ) (X : ∀ i, C i) : Prop := ∃ B, ∀ᶠ i in U.f, len _ (X i) ≤ B

variable [∀ i, LengthComplete (C i)]
variable {X Y : ∀ i, C i} (hx : Cheap U X) (hy : Cheap U Y)

@[reducible] def fiber (hx : Cheap U X) : CutSeq U where
  box i := ⟨Sb (X i)⟩
  bound := by
    change ∃ B, ∀ᶠ i in U.f, rk (⊤ : Sb (X i)) ≤ B
    simpa [Cheap] using hx

theorem Cheap.tendsto_len : Tendsto (fun i => len _ (X i)) U.f (𝓝 (fiber hx).mass) :=
  (fiber hx).tendsto_mass.congr fun i => by
    change rk (⊤ : Sb (X i)) = _
    simp

def forward (R : ∀ i, RelA (X i) (Y i)) : Ray (fiber hx) (fiber hy) :=
  ⟨fun i => (R i).push⟩

variable {R : ∀ i, RelA (X i) (Y i)}

omit [∀ i, LengthComplete (C i)] in
private theorem true_value {x y : τ → ℝ} {a b : ℝ}
    (hr : Tendsto (fun i => (R i).defect (len _)) U.f (𝓝 0))
    (ha : Tendsto x U.f (𝓝 a)) (hb : Tendsto y U.f (𝓝 b))
    (h : ∀ i, |x i - y i| ≤ (R i).defect (len _)) : a = b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp <| le_of_tendsto_of_tendsto' (ha.sub hb).abs hr h)

theorem forward_sound (hr : Tendsto (fun i => (R i).defect (len _)) U.f (𝓝 0)) :
    (forward hx hy R).Sound :=
  let f : Map (fiber hx) (fiber hy) :=
    { micro := fun i => (R i).push
      mono := .of_forall fun i => (R i).push_mono
      rk_eq := fun x => true_value hr ((fiber hy).tendsto_rk _) ((fiber hx).tendsto_rk x)
        (fun i => (R i).push_change ..)
      mass_eq := true_value hr hx.tendsto_len hy.tendsto_len (fun i => (R i).variation_le_defect _) }
  f.sound

theorem forward_inverse (hr : Tendsto (fun i => (R i).defect (len _)) U.f (𝓝 0)) (a) :
    (forward hy hx (fun i => (R i).flip)).cut ((forward hx hy R).cut a) = a := by
  obtain ⟨x,rfl⟩ := (fiber hx).lim_surjective a
  rw [(forward_sound hx hy hr).cut_lim,
    (forward_sound hy hx (R := fun i => (R i).flip) (by simpa using hr)).cut_lim]
  exact (fiber hx).lim_eq_of_error hr (.of_forall fun i => (R i).dist_push_push _)

theorem forward_reverse (hr : Tendsto (fun i => (R i).defect (len _)) U.f (𝓝 0)) (a) :
    (forward hx hy R).cut ((forward hy hx (fun i => (R i).flip)).cut a) = a := by
  simpa using forward_inverse hy hx (R := fun i => (R i).flip) (by simpa using hr) a

theorem forward_rigid (hr : Tendsto (fun i => (R i).defect (len _)) U.f (𝓝 0)) :
    (forward hx hy R).Rigid := by
  exact (forward_sound hx hy hr).rigid_of_inverse
    (forward_sound hy hx (R := fun i => (R i).flip) (by simpa using hr))
    (forward_inverse hx hy hr) (forward_reverse hx hy hr)

end CutSeq

namespace Panel.Session
open CutSeq

variable {Ω : τ → Type} (S : Session U Ω)

theorem cheap : Cheap U (fun i => (S.P i).J (S.X i)) := by
  refine ⟨16, ?_⟩
  simpa only [len_J] using S.size

theorem rigid_gate (e) : (S.gate e).Rigid :=
  forward_rigid S.cheap S.cheap
    (R := fun i => (((S.P i).gate (e i)).app (S.X i)).hom.asRel)
    (tendsto_const_nhds.congr fun _ => (RelA.defect_isIso _ (IsoA.hom_isIso _)).symm)

variable {S}

theorem Clean.rigid_turn {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι}
    (hL : S.Clean L) (e) : (S.turn L e).Rigid := by
  apply forward_rigid S.cheap S.cheap (R := fun i => (S.P i).turnRel (L i) (e i))
  apply squeeze_zero (fun i => RelA.defect_nonneg ..) (fun i => (S.P i).turnRel_defect ..)
  unfold Clean at hL
  simpa using hL.const_mul 2

variable {Y : ∀ i, S.C i}

theorem Good.vanish {R : ∀ i, RelA (S.X i) (Y i)} (hr : S.Good R) :
    Tendsto (fun i => ((S.P i).J.relMap (R i)).defect (len _)) U.f (𝓝 0) := by
  unfold Good at hr
  exact hr.congr fun i => ((S.P i).scales_J.defect_eq _).symm

theorem Good.rigid {R : ∀ i, RelA (S.X i) (Y i)} (hr : S.Good R) (hY : S.Suitable Y) :
    (S.convey hY R).Rigid :=
  forward_rigid S.cheap (S.focus Y hY).cheap hr.vanish

variable (S) {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

theorem grade_suitable (G : ∀ i, Grading (S.X i) (Y i) (κ i)) : S.Suitable Y := by
  filter_upwards [S.size] with i hi
  rw [(G i).len_eq]; exact hi

theorem grade_sound (hY : S.Suitable Y) (G : ∀ i, Grading (S.X i) (Y i) (κ i)) :
    (S.grade hY G).Sound :=
  let f : Map S.cuts (S.focus Y hY).cuts := Map.ofExact
    (fun i => ((S.P i).exactJ.gradingMap (G i)).grSub)
    (.of_forall fun _ => Grading.grSub_mono _)
    (.of_forall fun _ => Grading.rk_grSub _)
    (.of_forall fun _ => Grading.grSub_top _)
  f.sound

end Panel.Session
end OAI.NumberTheory.Langlands
