module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.TwinApply
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.Colors.TwinColors
public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Triple marginal identities in a wire system

The projective joint colors on three copies have the expected pair
marginals, including the product color for the outer pair. Express
as equations on wire-system cuts, ready to use on label cells.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
open scoped Ac

variable {C : Ac} {X Y : C}

private def conjug (e : IsoA X Y) : Mor X X →+* Mor Y Y where
  toFun f := e.inv ≫ₐ f ≫ₐ e.hom
  map_one' := by simp [Mor.one_def]
  map_zero' := by simp
  map_add' _ _ := by simp [Mor.seq_add,Mor.add_seq]
  map_mul' _ _ := by simp [Mor.mul_def]

private theorem conjug_eq (e : IsoA X Y) {f : Mor X X} {g : Mor Y Y}
    (h : f ≫ₐ e.hom = e.hom ≫ₐ g) : conjug e f = g := by
  change e.inv ≫ₐ f ≫ₐ e.hom = g
  simp [h]

variable [Tensor C]

private abbrev swap23 (X : C) := (IsoA.refl X).tensor (tBraid X X)
private def at12 (X : C) : Mor (X ⊗ₒ X) (X ⊗ₒ X) →+* Mor (X ⊗ₒ X ⊗ₒ X) (X ⊗ₒ X ⊗ₒ X) :=
  (conjug (tAssoc ..)).comp ((tRight X).endHom _)
private def at13 (X : C) := (conjug (swap23 X)).comp (at12 X)
private def at23 (X : C) := (tLeft X).endHom (X ⊗ₒ X)


private theorem place12 (f g : Mor X X) :
    at12 X (f ⊗ₐ g) = f ⊗ₐ g ⊗ₐ aid X :=
  conjug_eq _ (tAssoc_nat f g (aid X))

private theorem place13 (f g : Mor X X) :
    at13 X (f ⊗ₐ g) = f ⊗ₐ aid X ⊗ₐ g := by
  rw [at13,RingHom.comp_apply,place12]
  apply conjug_eq
  change _ ≫ₐ aid X ⊗ₐ (tBraid ..).hom = (aid X ⊗ₐ (tBraid ..).hom) ≫ₐ _
  rw [tMap_seq_tMap,tMap_seq_tMap,tBraid_nat,Mor.seq_aid,Mor.aid_seq]

section

variable (S : WireSys C)

private theorem range_conjug (f : Mor X X) (e : IsoA X Y) :
    S.map (conjug e f) ⊤ = S.map e.hom (S.map f ⊤) := by
  change S.map (e.inv ≫ₐ f ≫ₐ e.hom) ⊤ = _
  rw [S.map_seq,S.map_inv_top,S.map_seq]

private theorem range12 (f : Mor (X ⊗ₒ X) (X ⊗ₒ X)) :
    S.map (at12 X f) ⊤ = S.ten.cyl12 X (S.map f ⊤) := by
  rw [at12,RingHom.comp_apply,range_conjug,TensorPP.cyl12,TensorPP.cyl_map,
    TensorPP.cyl_top]
  rfl

private theorem range13 (f : Mor (X ⊗ₒ X) (X ⊗ₒ X)) :
    S.map (at13 X f) ⊤ = S.ten.cyl13 X (S.map f ⊤) := by
  rw [at13,RingHom.comp_apply,range_conjug,range12]
  rfl

private theorem range23 (f : Mor (X ⊗ₒ X) (X ⊗ₒ X)) :
    S.map (at23 X f) ⊤ = S.ten.lcyl X (S.map f ⊤) := by
  rw [TensorPP.lcyl_map,TensorPP.lcyl_top]
  rfl

end

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Coeff k C]
variable (r : F →ₐ[k] Mor X X)

public theorem disjointCommute (f : Mor X X) (g : Mor Y Y) :
    Commute (f ▷ₐ Y) (X ◁ₐ g) := by
  change _ ≫ₐ _ = _ ≫ₐ _
  rw [wl_seq_wr,wr_seq_wl]

@[expose] public def trio : Trip k F (Mor (X ⊗ₒ X ⊗ₒ X) (X ⊗ₒ X ⊗ₒ X)) where
  L := (wrAlg k _ _).comp r
  M := (wlAlg k _ _).comp (duet r).L
  R := (wlAlg k _ _).comp (duet r).R
  lm a b := disjointCommute (r a) ((duet r).L b)
  lr a b := disjointCommute (r a) ((duet r).R b)
  mr a b := ((duet r).cross a b).map (wlAlg k X _)

variable [FiniteDimensional k F] [IsGalois k F]

@[expose] public def pairColors : Colors Gal(F/k) (X ⊗ₒ X) where
  proj := (duet r).lamp
  orth _ _ := Pair.lamp_mul ..
  full := Pair.lamp_sum ..

@[expose] public def jointColors :
    Colors (Gal(F/k) × Gal(F/k)) (X ⊗ₒ X ⊗ₒ X) where
  proj := (trio r).joint
  orth i j := by
    classical
    rw [Trip.joint_mul]
    split <;> simp [*]
  full := Trip.joint_sum ..

variable (S : WireSys C)

public theorem marginal12 (s : Set Gal(F/k)) :
    S.map ((jointColors r).total (Prod.fst ⁻¹' s)) ⊤ =
      S.ten.cyl12 X (S.map ((pairColors r).total s) ⊤) := by
  rw [(jointColors r).marginal (pairColors r) (at12 X),range12]
  intro i
  change at12 X ((duet r).lamp i.1) * (trio r).joint i = (trio r).joint i
  rw [(duet r).map_lamp (trio r).LM,Trip.lm_joint]
  · intro a
    change at12 X (r a ▷ₐ X) = r a ▷ₐ (X ⊗ₒ X)
    rw [place12,tMap_aid]
  · intro a
    exact place12 (aid X) (r a)

public theorem marginal23 (s : Set Gal(F/k)) :
    S.map ((jointColors r).total (Prod.snd ⁻¹' s)) ⊤ =
      S.ten.lcyl X (S.map ((pairColors r).total s) ⊤) := by
  rw [(jointColors r).marginal (pairColors r) (at23 X),range23]
  intro i
  change at23 X ((duet r).lamp i.2) * (trio r).joint i = (trio r).joint i
  rw [(duet r).map_lamp (trio r).MR _ (fun _ => rfl) (fun _ => rfl),Trip.mr_joint]

public theorem marginal13 (s : Set Gal(F/k)) :
    S.map ((jointColors r).total ((fun i => i.1 * i.2) ⁻¹' s)) ⊤ =
      S.ten.cyl13 X (S.map ((pairColors r).total s) ⊤) := by
  rw [(jointColors r).marginal (pairColors r) (at13 X),range13]
  intro i
  change at13 X ((duet r).lamp (i.1 * i.2)) * (trio r).joint i = (trio r).joint i
  rw [(duet r).map_lamp (trio r).LR,Trip.lr_joint]
  · intro a
    change at13 X (r a ▷ₐ X) = r a ▷ₐ (X ⊗ₒ X)
    rw [place13,tMap_aid]
  · intro a
    exact place13 (aid X) (r a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
