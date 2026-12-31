module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Rule.Door
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.AG.Coin

/-! Residue rule in standard coordinates. -/

@[expose] public section

noncomputable section
open CategoryTheory Matrix

namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open AG LatticeModifications.Lat

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] {X : Space k}
    {G : GD X} {s : GhostSystem p G n}
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {L : s.Lat} {c : G.Coin (Fin n)}

local notation "res" => WittVector.constantCoeff

/-- The changes-of-frame are integral in a way compatible with c. -/
def Ink (s : GhostSystem p G n) (c : G.Coin (Fin n)) : Prop :=
  ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (a : G.arr A),
    ∃ w : Matrix (Fin n) (Fin n) (WittVector p A),
      w.map (algebraMap _ _) = (s.mat a).val ∧ w.map res = c.mat a

def Standard (L : s.Lat) : Prop :=
  ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A), L.atPt x = std p n A

namespace Standard

variable (h : L.Standard)

def coord (x : X A) :
    (L.atPt x).sub ≃ₗ[WittVector p A] (Fin n → WittVector p A) :=
  (LinearEquiv.ofEq _ _ (congrArg Lat.sub (h A x))).trans (stdEquiv ..).symm

lemma val (x : X A) (v) (i) :
    algebraMap _ _ (h.coord x v i) = v.val i :=
  congrArg (fun w : (std p n A).sub ↦ w.val i) ((stdEquiv ..).apply_symm_apply _)

def rule (hc : Ink s c) : L.Rule c.eqc where
  app x :=
    { toFun := fun v i ↦ res (h.coord x v i)
      map_add' := fun u v ↦ funext fun i ↦ by
        rw [map_add]
        exact map_add _ _ _
      map_smul' := fun a v ↦ funext fun i ↦ by
        rw [map_smul]
        exact map_mul _ _ _ }
  map {A B} _ _ {x y} φ e v := by
    funext i
    have eq : WittVector.map φ.hom.toRingHom (h.coord x v i) =
        h.coord y (L.base φ e v) i := by
      apply Ghost.witt_injective
      rw [← Ghost.map_witt, val, val, base_val]
    change φ _ = res (h.coord y (L.base φ e v) i)
    rw [← eq]
    rfl
  act {A} _ {x y a} e v := by
    obtain ⟨w, hw, hr⟩ := hc A a
    have eq : w *ᵥ h.coord x v = h.coord y (L.changeBasis e v) := by
      funext i
      apply Ghost.witt_injective
      rw [RingHom.map_mulVec, val, changeBasis_val]
      rw [hw, show algebraMap (WittVector p A) (Ghost p A) ∘ h.coord x v = v.val
        from funext (h.val x v)]
      rfl
    change c.mat a *ᵥ (res ∘ h.coord x v) = res ∘ h.coord y (L.changeBasis e v)
    rw [← eq, ← hr]
    exact funext fun i ↦ (RingHom.map_mulVec res w (h.coord x v) i).symm

lemma rule_surj (hc : Ink s c) (x : X A) : Function.Surjective ((h.rule hc).app x) := by
  intro m
  refine ⟨(h.coord x).symm (WittVector.teichmuller p ∘ m), ?_⟩
  change res ∘ h.coord x _ = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  exact WittVector.teichmuller_coeff_zero p (m i)

end Standard

def Rule.postMap {E F : EQC G} (r : L.Rule E) (f : E ⟶ F) : L.Rule F where
  app x := (f.hom.appL x).comp (r.app x)
  map φ e v := (f.hom.naturality φ e (r.app _ v)).symm.trans (congrArg _ (r.map φ e v))
  act e v := (f.app_act e (r.app _ v)).symm.trans (congrArg _ (r.act e v))

lemma Ink.pull {Y : Space k} {H : GD Y} {f : Y ⟶ X} (hc : Ink s c) (F : H.Map G f) :
    Ink (s.pull F) (c.pull F) :=
  fun A _ a ↦ hc A (F.arr.app a)

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
