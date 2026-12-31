module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.DSym

/-! Presentation and change of tropical symbols. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

variable (k)
open Deco

def dRaw : Record (dSheaf k) where
  sheaf := isSheaf_d k
  raw X := (obj X).DRaw
  map f := (arrow_hom f).dMap
  null x := x = 0
  π X := (obj X).drep
  natural f := (arrow_hom f).dmap_drep
  surj z := (locally_dsym z).mono fun _ _ ⟨x,_,e⟩ => ⟨draw _ x, e⟩
  kill h := h ▸ map_zero _
  ker {X w} hw := by
    obtain ⟨x, hx, rfl⟩ := exists_draw w
    refine (dsym_zero_locally hx hw).mono fun Y f h => ?_
    rw [(arrow_hom f).dMap_draw hx]
    exact (draw_zero_iff h.ok).mpr h

variable {k} {R : CommAlgCat.{0} k} {S : CommAlgCat.{0} l}

structure MatchTrop (d : Deco R) (b : Deco S) where
  map : Trop k d.Mer ≃ₗ[ℚ] Trop l b.Mer
  pays {x e} : d.DPays x e ↔ b.DPays (fun i => map (x i)) e

namespace MatchTrop

variable {d : Deco R} {b : Deco S} (u : MatchTrop d b)

/-- Reindexing sequences. -/
def along : d.DSeq ≃ₗ[ℚ] b.DSeq :=
  LinearEquiv.piCongrRight (fun _ => u.map)

theorem ok {x} : d.DOk x ↔ b.DOk (u.along x) :=
  exists_congr fun _ => u.pays

theorem null {x} : d.DNull x ↔ b.DNull (u.along x) :=
  exists_congr fun _ => and_congr u.pays Iff.rfl

def applyAdd : d.DRaw →+ b.DRaw :=
  QuotientAddGroup.map _ _
    (((u.along.toLinearMap.toAddMonoidHom).comp d.dAdm.subtype).codRestrict b.dAdm
      (fun x => u.ok.mp x.2))
    (fun _ hx => u.null.mp hx)

theorem apply_draw (x : d.DSeq) :
    u.applyAdd (d.draw x) = b.draw (u.along x) := by
  by_cases h : d.DOk x
  · rw [draw_eq_mk h, draw_eq_mk (u.ok.mp h)]
    rfl
  · simp [draw, ← u.ok, h]

def apply : d.DRaw →ₗ[ℝ] b.DRaw where
  __ := u.applyAdd
  map_smul' a z := by
    obtain ⟨x,⟨e,p⟩,rfl⟩ := exists_draw z
    obtain ⟨q,hq⟩ := _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.exists_fast a e
    have p' : b.DPays (u.along x) e := u.pays.mp p
    change u.applyAdd (a • d.draw x) = a • u.applyAdd (d.draw x)
    rw [apply_draw, ← draw_fast p hq, ← draw_fast p' hq, apply_draw]
    exact congrArg _ (funext fun i => map_smul u.map (q i) (x i))


private theorem bijective : Function.Bijective u.apply := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro z h
    obtain ⟨x,hx,rfl⟩ := exists_draw z
    exact (draw_zero_iff hx).mpr (u.null.mpr ((draw_zero_iff (u.ok.mp hx)).mp
      ((u.apply_draw x).symm.trans h)))
  · intro z
    obtain ⟨x,-,rfl⟩ := exists_draw z
    obtain ⟨y,rfl⟩ := u.along.surjective x
    exact ⟨_,u.apply_draw y⟩

@[no_expose] def change : d.DRaw ≃ₗ[ℝ] b.DRaw :=
  LinearEquiv.ofBijective _ u.bijective

theorem change_draw (x : d.DSeq) :
    u.change (d.draw x) = b.draw (u.along x) := u.apply_draw x

theorem natural {R' S' d' b'} (v : MatchTrop d' b')
    {f : R ⟶ R'} {g : S ⟶ S'} (p : d.Hom d' f) (q : b.Hom b' g)
    (comm : ∀ x, v.map (Trop.map p.merMap.hom x) = Trop.map q.merMap.hom (u.map x)) (z) :
    v.change (p.dMap z) = q.dMap (u.change z) := by
  obtain ⟨x,ok,rfl⟩ := exists_draw z
  rw [p.dMap_draw ok, change_draw, change_draw, q.dMap_draw (u.ok.mp ok)]
  exact congrArg _ (funext fun _ => comm _)

end MatchTrop

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
