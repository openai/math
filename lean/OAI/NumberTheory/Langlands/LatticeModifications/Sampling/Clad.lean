module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RawPack
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Raster
public import OAI.NumberTheory.Langlands.AG.UltraCharted

/-! # A packed badge and its coarse shadow -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Langlands
open Langlands.AG Space Wall Langlands.UFrame Filter _root_.CategoryTheory
open scoped Ultra Pallet

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

local instance perfAO : PerfectRing T.AO R.p := inferInstanceAs (PerfectRing T.O R.p)

def foam (x : I → C.Framed) : S.atlas ⊤ T.AO :=
  (S.atlas _).map (U.ult _ ≫ T.vO) (rawPack (fun i => (x i).pilot.data))

structure Clad (x : I → C.Framed) (b : Badge S T.AO) : Prop where
  data : foam T x = b.data
  fine : ∃ a : Badge S (PowAlg I R.home),
    (∀ i, a.map (proj _ i) = (x i).pilot.badge) ∧
    a.map (U.ult _) = b.map T.oL

def powerMap {A B : R.Alg} (f : A ⟶ B) : PowAlg I A ⟶ PowAlg I B :=
  family (fun i => proj _ i ≫ f)

lemma ult_lace :
    powerMap F.red ≫ U.ult _ = (U.ult _ ≫ T.vO) ≫ T.oL := by
  rw [Category.assoc,T.oL_wash]
  ext a; rfl


open MulOpposite _root_.Topology

lemma clad_rotate [Raster R] [S.OrbitLaw] [UltraCharted R.k]
    (v : Y.Valid) (sp : Charted O.sp)
    (ct : Y.Activation r C) (d : I → D.Stone)
    (x : I → C.Framed) (w : I → F.Vec σ)
    (z : RootPt Y.special T.AO)
    (raw : foam T x = z.badge.data)
    (wash : T.Wash (Y.spIncl.app z.pt) (fun i => ct.pt (d i) (x i) (w i))) :
    ∃ (j : I → R.JAll) (ℓ : D.Stone),
      Clad T (fun i => (j i)⁻¹ • x i) z.badge ∧
      Tendsto (fun i => op (j i) • d i) U.f (𝓝 ℓ) ∧
      ℓ ∈ z.event r := by
  let t i := ct.root (d i) (x i) (w i)
  let a := rawPack (fun i => (x i).pilot.data)
  let b := (S.atlas _).map (powerMap F.red) a
  have ah i : (S.atlas _).map (proj _ i) b = (t i).badge.data := by
    unfold b powerMap a
    rw [← (S.atlas _).map_comp,family_proj,(S.atlas _).map_comp,rawPack_proj]
    exact (x i).pilot.red
  have bh : (S.atlas _).map (U.ult _) b = (z.badge.map T.oL).data := by
    unfold b
    rw [← (S.atlas _).map_comp,ult_lace T,(S.atlas _).map_comp,
      Badge.map_data,←raw]
    rfl
  have field : VClosed R.home := VClosed.field R.k

  have exact_sp := sp.repExact U field
  obtain ⟨c,j,ℓ,_,cz,ci,l,e⟩ :=
    matching_event U v.layer exact_sp b t d ah (.of_forall fun _ => ct.event ..)
      T.o_vClosed (f := T.oL) (inferInstanceAs (IsLocalHom T.residue)) z bh (by
        obtain ⟨q,hq⟩ := exact_sp.realize (fun i => Y.special.map.app (t i).pt)
        suffices Y.special.map.app (Y.special.space.map T.oL z.pt) = q by rwa [this]
        have hp := wash.fine.app Y.map
        rw [←Y.spIncl.naturality] at hp
        apply Subtype.ext
        change O.spIncl.app _ = O.spIncl.app _
        rw [←Y.cart.w_app]
        refine ((v.layer.charted.repExact U field).eq_iff hp (hq.app O.spIncl)).mpr (.of_forall ?_)
        intro i
        simp only [Function.comp_apply,ct.red]
        exact congrArg (·.app (t i).pt) Y.cart.w)
  refine ⟨j,ℓ,⟨?_,c,fun i => ?_,cz⟩,l,e⟩
  · simpa [foam,Scene.Framed.pilot_smul] using raw
  rw [ci,Scene.Framed.pilot_smul]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
