module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clad
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RiderWash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Accessible

/-! # Badge for a spray tip -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra

attribute [local instance] perfAO

namespace SprayTip

open Langlands

variable {T} {p : Face H} {y : I → Rider W ct ℓ p}
         (t : SprayTip T (p := p) (fun n => (y n).lift))

open Shape

lemma raw_pow :
    (S.forget le_top).app (rawPack (fun n => (y n).frame.pilot.data)) =
    (dataMap Y).app (p.point (family (fun n => (y n).lift))) := by
  apply raw_ext
  intro n
  rw [←(S.forget _).naturality,rawPack_proj,←(dataMap Y).naturality]
  change _ = (dataMap Y).app (Y.space.map _ (Y.space.map _ _))
  rw [← Y.space.map_comp,family_proj]
  exact (y n).raw.symm

lemma foam_raw :
    (S.forget le_top).app (foam T (fun n => (y n).frame)) =
    (dataMap Y).app (Y.spIncl.app t.z) := by
  rw [foam,(S.forget _).naturality,raw_pow,←(dataMap Y).naturality,←t.eq]
  rw [TwoStage.stub]
  change (dataMap Y).app (Y.space.map _ (Y.space.map _ _)) = _
  rw [← Y.space.map_comp]
  rfl


lemma badge {c} (h : CompactSupport c) (edge : ∀ q, point t.z q ∈ c.set) :
    ∃ z : RootPt Y.special T.AO, z.pt = t.z ∧ z.badge.data = foam T (fun n => (y n).frame) := by
  have e : (S.forget le_top).app (foam T (fun n => (y n).frame)) =
      O.spBase.app (Y.special.map.app t.z) := by
    rw [t.foam_raw]
    change O.base.app (Y.map.app _) = _
    rw [Y.cart.w_app]; rfl
  obtain ⟨b,hb⟩ := h T.o_vClosed t.z edge _ e
  exact ⟨⟨b,t.z,(congrArg (S.forget _).app hb).trans e⟩,rfl,hb⟩


end SprayTip

open Shape

lemma knit_pad [NeZero O.level] {p : Face H} {y : I → Rider W ct ℓ p}
    {x : Rider W ct ℓ p} (knit : ∀ n, x.Knits (y n)) :
    let z := foam T (fun n => (y n).frame)
    ∃ pad : S.atlas O.level ⟶ S.atlas ⊤, pad.app ((S.forget le_top).app z) = z := by
  have h : 0 < (O.level : ℕ∞) := by exact_mod_cast NeZero.pos O.level
  let v := rawPack (fun n => (y n).frame.pilot.data)
  let w := (S.atlas ⊤).map (family (fun _ : I => 𝟙 _)) x.frame.pilot.data
  have e : v = stitch h w ((S.forget le_top).app v) := by
    apply raw_ext
    intro n
    unfold v w
    rw [rawPack_proj,map_stitch,← (S.atlas _).map_comp,family_proj,(S.atlas _).map_id,
      ← (S.forget _).naturality,rawPack_proj,← (y n).raw]
    exact knit n
  let a := U.ult F.ring ≫ T.vO
  have b : (S.atlas ⊤).map a w =
      (S.atlas ⊤).map (fromBase _) x.frame.pilot.badge.data := by
    unfold w
    rw [← (S.atlas _).map_comp]
    rw [show family (fun _ => 𝟙 _) ≫ a = F.red ≫ fromBase _ by
      rw [← T.std_vO]
      exact (Category.assoc ..).symm]
    rw [(S.atlas _).map_comp,x.frame.pilot.red]

  have eq := congrArg ((S.atlas _).map a) e
  rw [map_stitch,b,← (S.forget _).naturality] at eq
  let pad : S.atlas O.level ⟶ S.atlas ⊤ :=
    { app := fun {A} => stitch h ((S.atlas _).map (fromBase A) x.frame.pilot.badge.data)
      naturality := fun f _ => by rw [map_stitch,← (S.atlas _).map_comp,fromBase_comp] }
  exact ⟨pad,eq.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
