module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.GhostGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicExt

/-! # Gauge invariance for relative Picard classes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
variable {X : Space k} {G : GD X} {n : ℕ} {s t : GhostSystem p G n}
variable (g : s.ReGauge t) (L : s.Lat)

/-- Transport vectors via gauge. -/
def shift {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    (L.atPt x).sub ≃ₗ[WittVector p A] ((L.gauge g).atPt x).sub :=
  Lat.transportEquiv (MatUnit.aut (g.mat x)) _

lemma shift_val {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v) :
    (L.shift g x v).val = MatUnit.aut (g.mat x) v.val := rfl

def Rule.unshift {E : EQC G} (f : (L.gauge g).Rule E) : L.Rule E where
  app x := (f.app x).comp (L.shift g x).toLinearMap
  map φ h v := by
    cases h
    rw [LinearMap.comp_apply,LinearMap.comp_apply,f.map]
    apply congrArg
    apply Subtype.ext
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, shift_val,g.map]
    funext i
    rw [base_val,shift_val]
    exact congrFun (MatUnit.aut_map (Ghost.map φ.hom.toRingHom) _ v.val).symm i
  act e v := by
    rcases e with ⟨rfl,rfl⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,f.act]
    apply congrArg
    apply Subtype.ext
    rw [LinearEquiv.coe_coe,LinearEquiv.coe_coe, changeBasis_val, shift_val, shift_val,
        changeBasis_val, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply,
        ← map_mul, ← map_mul, g.comm]

variable {L} {M : s.Lat}
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

lemma Down.quot_gauge {r} (h : L.Down r M) :
    Nonempty (L.quot M h.le ≅ (L.gauge g).quot (M.gauge g) (h.gauge g).le) := by
  refine h.iso_of_rule (h.gauge g).hasRank
    (Rule.unshift g L (projRule _ _ (h.gauge g).le)) ?_ ?_
  · intro A _ x v hv
    exact proj_zero _ _ _ (L.shift g x v)
      (M.shift g x ⟨v.val,hv⟩).property
  · intro A _ x
    exact (surj_proj _ _ (h.gauge g).le x).comp (L.shift g x).surjective

variable [RelPicAPI p k]

lemma Near.relPic_gauge (h : L.Near M) :
    (L.gauge g).relPic (M.gauge g) = L.relPic M := by
  refine RelPicAPI.resolve h fun u w => ?_
  rw [(h.gauge g).pull_relPic u, h.pull_relPic u]
  refine w.relPic_eq (Lat.gauge (g.pull u)) (fun d => d.gauge _) ?_
  intro P Q d
  exact (d.relPic_congr (d.gauge _) (d.quot_gauge _).some).symm

lemma Near.relPic_shrink (h : L.Near M) (i : ℤ) :
    (L.shrink i).relPic (M.shrink i) = L.relPic M := by
  simpa only [gauge_scale] using h.relPic_gauge (s.scaleGauge i)

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
