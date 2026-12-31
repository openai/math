module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Pull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast

/-!
# Taking an earlier model along a zoom

First pull along a monomial. This is the essential geometry.
Then recast the model at higher accuracy (changing the tag
polynomial within the pulled precision).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open _root_.CategoryTheory AG Space Shape Crewed

variable {R : Roster} {S : Shape R}

section

variable (r : Reed S) (e : ℕ+)

def dry : Reed.Map r.layer.reed r where
  f := r.openDry
  eqv := r.openDry_equivariant
  base x := (r.dry_over x).trans (S.forget_refl _).symm

def monomial : r.layer.Map r.layer :=
  (dry r).total e

lemma monomial_sp : (monomial r e).sp = 𝟙 _ :=
  (cancel_mono r.openDry).mp (((dry r).sp e).trans (Category.id_comp _).symm)

end

variable {A B : Ordnance S} {O : Layer S} {e : ℕ+}
variable [AirAPI S] [ClimateAPI S]

lemma combine {X : A.Cell O} {Y : B.Cell O} {T : Trait S}
    {Z : Model O T} (nice : Z.Nice)
    (m : Z.Map X.M) (h : Z.act.Equivariant X.M.act m.map)
    (ram : m.layer.e = e) (sp : m.layer.sp = 𝟙 _)
    (u : Z.Recast Y.M) : Nonempty (Gem e X Y) := by
  let r : Y.M.Map Z := ⟨.refl O, _, u.over, u.special, u.sp⟩
  let f := m.farmMap h
  refine ⟨r.trans m, ?_, sp, u.fee.comp f.transplant.fee, ?_, ?_, ?_⟩
  · exact (one_mul _).trans ram
  · rw [LinearMap.comp_apply, f.fee_scalar, map_nsmul, u.scalar, show f.layer.e = e from ram]
  · have ok := f.ok nice.climate.good.toRegular X.nice.climate.good.toRegular
    change (Farm.Transplant.mk _ _
      (r.special.trans m.special).gdMap : X.farm.Transplant Y.farm).OK
    rw [Special.Map.gd_trans]
    exact u.ok.comp ok
  · intro V y hy hx d
    have hz : Z.farm.param.val (u.iso.hom.app y) ≠ 0 := by
      rw [u.param]
      exact hy
    exact (u.eval V y hy hz _).trans (VDivR.eval_pull ..)

lemma faceted [DeltaAPI R.toGround] [RecastAPI S] : Faceted S where
  rise {A B e r} h X := by
    obtain ⟨Z,n,s,m,hf,i,_⟩ :=
      pullLoose (monomial r e) X.nice.layer X.nice.toPolarized X.loose
    obtain ⟨Y,ny,sy,⟨u⟩⟩ := n.retag s B.T B.N h.fit h.precision
    exact ⟨⟨Y, ny, sy, h.floor.trans X.high⟩,
      combine n m i (by rw [hf]; rfl) (by rw [hf]; exact monomial_sp ..) u⟩

/-- Literal pull of fees on bare spaces. -/
lemma Gem.bare_fee {X : A.Cell O} {Y : B.Cell O} (g : Gem e X Y) (d) :
    VDivR.bare (g.fee d) = VDivR.barePull g.away d := by
  have k : Y.farm.Climate := Y.nice.climate
  obtain ⟨w,hw⟩ := k.bareR.2 (VDivR.barePull g.away d)
  rw [← hw]
  refine congrArg _ ?_
  obtain ⟨rows⟩ := k.rows
  apply rows.ext k.good
  intro j
  let s := rows.row j
  change VDivR.eval s.A s.x s.hx (g.fee d) = VDivR.eval s.A s.x s.hx w
  have hx := g.away.ne s.A s.hx
  have hy : Y.farm.param.bare.val s.x ≠ 0 := s.hx
  refine (g.eval s.A s.x s.hx hx d).trans ?_
  calc
    _ = VDivR.eval s.A s.x hy (VDivR.barePull g.away d) :=
      (VDivR.eval_pull ..).symm
    _ = VDivR.eval s.A s.x hy (VDivR.bare w) := by rw [hw]
    _ = _ := VDivR.eval_pull ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
