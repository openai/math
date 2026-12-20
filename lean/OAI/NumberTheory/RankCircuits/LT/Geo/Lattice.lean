module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Scope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

variable (q : Token t) (S : Finset Row) (a : ℝ)

def post : Subgroup q.p.torus :=
  (scope F S).comap (Ade.diagG.comp q.p.torus.subtype)

abbrev Dock := post q S × Step

def release (p : Dock q S) : Mast q := (p.1,p.2)

theorem release_injective : Function.Injective (release q S) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun x : Mast q => x.2) e)

def hawse : Dock q S →* GL2 (Ade F) :=
  (wall F a).comp ((q.p.torus.subtype.comp (post q S).subtype).prodMap (MonoidHom.id _))

theorem hawse_eq (z m) :
    hawse q S a (z,m) = boom F a m * Ade.diagG z.val.val := wall_eq a (z.val.val,m)

def lattice : Dock q S →* Deck q S :=
  MonoidHom.pi fun r => ((Ade.getG r).comp (hawse q S a)).codRestrict _ (by
    rintro ⟨z,m⟩
    rw [Reed.mem,Token.loc,← Reed.map_mat,← Ade.getG_diagG, MonoidHom.comp_apply]
    refine Commute.map ?_ (Ade.getG _)
    rw [hawse_eq]
    exact (boom_comm ..).mul_left ((q.p.mem.mp z.val.property).map _))

namespace Side

variable (s : Side t K)

theorem line_map (r : Mast q) :
    s.line a q r = Ade.mapG s.i (wall F a (r.1.val,r.2)) := (map_wall s.i a (r.1.val,r.2)).symm

theorem line_lat (p : Dock q S) :
    head K S (s.line a q (release q S p)) = s.inc S q (lattice q S a p) := by
  rw [s.line_map]
  funext r
  exact Ade.getG_mapG s.i r (hawse q S a p)

theorem line_range :
    ∀ᶠ T in atTop, ∀ r, s.line a q r ∈ scope K T ↔ ∃ p, release q T p = r := by
  filter_upwards [scope_large (isCompact_singleton (x := scalar (Ade.dial F a)))] with T h r
  have hz : boom F a r.2 ∈ scope F T := by
    change scalar (Ade.dial F a ^ r.2.toAdd) ∈ scope F T
    rw [map_zpow]
    exact (scope F T).zpow_mem (h rfl) _
  rw [s.line_map,scope_map,wall_eq,(scope F T).mul_mem_cancel_left hz]
  constructor
  · intro hx
    exact ⟨(⟨_,hx⟩,r.2),rfl⟩
  · rintro ⟨p,rfl⟩
    exact p.1.2

end Side

theorem lattice_scale (n : ℕ) (z m) :
    lattice q S (n*a) (z,m) = lattice q S a (z,m^n) := by
  funext r
  apply Subtype.ext
  change Ade.getG _ (hawse _ _ _ _) = Ade.getG _ (hawse _ _ _ _)
  rw [hawse_eq,hawse_eq]
  simp only [boom,MonoidHom.comp_apply,map_pow,knob_scale]

private theorem tracks {X : Type} {n : ℕ} [NeZero n] :
    Function.Bijective (fun p : (X × Step) × Fin n =>
      (p.1.1, Multiplicative.ofAdd (p.2.val : ℤ) * p.1.2 ^ n)) := by
  let e : Step × Fin n ≃ Step :=
    (Multiplicative.toAdd.prodCongr (Equiv.refl _)).trans
      ((Int.divModEquiv n).symm.trans Multiplicative.ofAdd)
  let g := (Equiv.prodAssoc X Step (Fin n)).trans ((Equiv.refl _).prodCongr e)
  convert g.bijective using 1
  funext p
  refine Prod.ext rfl ?_
  apply Multiplicative.toAdd.injective
  simp [g,e]
  ring

instance {R : Type} [CommRing R] [TopologicalSpace R]
    [SecondCountableTopology (GL2 R)] (p : Reed R) :
    SecondCountableTopology p.torus :=
  IsInducing.subtypeVal.secondCountableTopology

theorem lattice_transfer (n : ℕ) [NeZero n] {w} (hw : Curtain (lattice q S a) w)
    (μ : Measure (Deck q S)) [μ.IsHaarMeasure] :
    ∃ v, Curtain (lattice q S (n*a)) v ∧ (∫ z, v z ∂μ) = n * ∫ z, w z ∂μ := by
  let t' (i : Fin n) := lattice q S a (1, Multiplicative.ofAdd (i.val : ℤ))
  refine hw.transfer μ t' _ tracks ?_
  rintro ⟨z,m⟩ i
  rw [lattice_scale]
  unfold t'
  rw [← map_mul]
  congr 1
  exact Prod.ext (one_mul z).symm rfl

end OAI.NumberTheory.RankCircuits.LT.Geo
