module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FlatArc
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Regular

/-!
# Square solutions on affinoid covers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam

open AlgebraicGeometry.Langlands

open Set Exchange

variable {G : Ground} {F : FieldOver G} {A : House F.K}

local notation "Q" A:max => F.perf A
local notation "R" A:max => Osc.ball (Q A)

abbrev Door.osc (d : Door A) := F.mapPerf d.res

set_option backward.isDefEq.respectTransparency.types false in
lemma Door.more_osc (d : Door A) (e : Door d.obj) :
    (d.more e).osc = e.osc.comp d.osc := by
  apply Osc.Hom.ext
  apply AlgHom.ext
  intro x
  change Ban.map (e.res.comp d.res) x = Ban.map e.res (Ban.map d.res x)
  ext y
  simp [AlgHom.comp_assoc]

lemma at_le (x : R A) (z) : ‖(F.eval z).ball x‖ ≤ 1 :=
  ((F.eval z).ball x).2

lemma divide {x y : R A} {c : ℝ} (hc : 0 < c)
    (hx : ∀ z, c ≤ ‖(F.eval z).ball x‖)
    (hy : ∀ z, ‖(F.eval z).ball y‖ ≤ ‖(F.eval z).ball x‖) : x ∣ y := by
  obtain ⟨b,e⟩ : (x.val : Ban F.K A) ∣ y.val := (ban_unit (f := x.val) hc hx).dvd
  have h : ‖b‖ ≤ 1 := by
    refine (Ban.norm_le_iff zero_le_one).mpr fun z => ?_
    have l : ‖Ban.eval z y.val‖ ≤ ‖Ban.eval z x.val‖ := hy z
    rw [e] at l
    have m : Ban.eval z (x.val * b) = _ := map_mul (Ban.eval z) x.val b
    rw [m,norm_mul] at l
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (hc.trans_le (hx z))
  exact ⟨⟨b,h⟩,Subtype.ext e⟩

lemma hit {s : Set (R A)} (hs : Ideal.span s = ⊤) z :
    ∃ a ∈ s, 1 ≤ ‖(F.eval z).ball a‖ := by
  by_contra! n
  have p (a : R A) (ha : a ∈ Ideal.span s) : ‖(F.eval z).ball a‖ < 1 := by
    induction ha using Submodule.span_induction with
    | mem _ h => exact n _ h
    | zero => simp
    | add _ _ _ _ h k =>
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt h k)
    | smul x _ _ h =>
      rw [smul_eq_mul,map_mul]
      exact (norm_mul_le ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (at_le x z)).trans_lt h)
  simpa using p 1 (by rw [hs]; trivial)

lemma special {t : R A} (ht : ‖t‖ < 1) (p : Door A → Prop)
    (h : ∀ I : Ideal (R A), I.IsPrime → t ∈ I →
      ∃ f ∉ I, ∀ d, IsUnit (d.osc.ball f) → p d) :
    Around A p := by
  let s := {f : R A | ∀ d, IsUnit (d.osc.ball f) → p d}
  have : Ideal.span (insert t s) = ⊤ := by
    by_contra n
    obtain ⟨I,m,r⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨f,hf,u⟩ := h I m.isPrime (r (Ideal.subset_span (mem_insert _ _)))
    exact hf (r (Ideal.subset_span (.inr u)))
  obtain ⟨v,r,w⟩ := (Ideal.span_eq_top_iff_finite _).mp this
  obtain ⟨z⟩ : Nonempty (A →ₐ[F.K] F.K) := Affinoid.nonempty_pt _
  have : Nonempty v :=
    let ⟨a,b,_⟩ := hit w z; ⟨⟨a,b⟩⟩
  refine (champion (fun a : v => a.val.val) zero_lt_one
    (fun y => let ⟨a,b,c⟩ := hit w y; ⟨⟨a,b⟩,c⟩)).mono ?_
  rintro d ⟨⟨f,hf⟩,hi⟩
  have l (y) : 1 ≤ ‖(F.eval y).ball (d.osc.ball f)‖ := (hi y).1
  rcases r hf with e|u
  · change f = t at e
    obtain ⟨y⟩ : Nonempty (d.obj →ₐ[F.K] F.K) := Affinoid.nonempty_pt _
    subst f
    exact (ht.not_ge ((l y).trans (((F.eval y).comp d.osc).bound t.val))).elim
  · exact u d (isUnit_iff_dvd_one.mpr (divide zero_lt_one l fun y => by simpa using l y))

lemma principal {S : Set (R A)} (hs : S.Finite) {t} (ht : t ∈ S)
    {c : ℝ} (hc : 0 < c) (l : ∀ z, c ≤ ‖(F.eval z).ball t‖) :
    Around A fun d => ∃ u v, d.osc.ball t = u*v ∧
      (Ideal.span S).map d.osc.ball = Ideal.span {u} := by
  have := hs.fintype
  have : Nonempty S := ⟨⟨_,ht⟩⟩
  refine (champion (fun i : S => i.val.val) hc (fun z => ⟨⟨t,ht⟩,l z⟩)).mono ?_
  rintro d ⟨a,h⟩
  have p (b) (hb : b ∈ S) : d.osc.ball a.val ∣ d.osc.ball b :=
    divide hc (fun y => (h y).1) (fun y => (h y).2 ⟨_,hb⟩)
  obtain ⟨v,e⟩ := p _ ht
  refine ⟨_,_,e,?_⟩
  rw [Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (singleton_subset_iff.mpr
    (Ideal.subset_span (mem_image_of_mem _ a.property))))
  rintro _ ⟨b,hb,rfl⟩
  exact Ideal.mem_span_singleton.mpr (p b hb)

def Cloven (F : FieldOver G) (γ α : Tag G.p F.K) : Prop :=
  ∃ T : Tile G.p F.osc.ball, T.γ = γ.α ∧ T.α = α.α ∧ IsUnit (T.ea-T.eg) ∧
    T.t ≠ 0 ∧ ‖T.t‖ < 1

variable {γ α : Tag G.p F.K}

lemma good {T : Tile G.p F.osc.ball} (e : T.γ = γ.α) (d : T.α = α.α)
    (u : IsUnit (T.ea-T.eg)) (n : T.t ≠ 0) (B : Osc F) :
    (T.map B.incl.ball).Good where
  reg_t := by
    have nl : IsUnit T.t.val := (isUnit_iff_ne_zero.mpr fun h => n (Subtype.ext h))
    have m := (nl.map B.incl.app).isRegular
    exact ⟨fun _ _ h => Subtype.ext (m.left (congrArg Subtype.val h)),
      fun _ _ h => Subtype.ext (m.right (congrArg Subtype.val h))⟩
  unit := (map_sub (WittVector.map B.incl.ball) T.ea T.eg) ▸ u.map _
  reg_γ := by
    rw [Tile.map_γ,e]
    exact (γ.map _ B.incl.depthBound).regular
  reg_α := by
    rw [Tile.map_α,d]
    exact (α.map _ B.incl.depthBound).regular

lemma tile_more (T : Tile G.p F.osc.ball) (d : Door A) :
    ((T.map (Q A).incl.ball).map d.osc.ball) = T.map (Q d.obj).incl.ball := by
  exact congrArg (fun i => T.map i.ball) d.osc.comp_incl

variable {n : ℕ} {E : Type} {x y : Step n E}

lemma chart (x y : Step n E) (T : Tile G.p F.osc.ball) (tn : T.t ≠ 0)
    (g : Gauge n E (Q A).W) :
    Around A fun d => ∃ u v,
      Chart x y (T.map (Q d.obj).incl.ball) (Gauge.map d.osc.w g) u v := by
  let t := (Q A).incl.ball T.t
  let b := Gauge.map WittVector.constantCoeff g
  let S := probe y b '' {i | x.blockPred y.factor y.down i}
  have l (z) : ‖T.t‖ ≤ ‖(F.eval z).ball t‖ :=
    le_of_eq (congrArg (fun a => ‖a.ball T.t‖) (F.eval z).comp_incl.symm)
  have hs : S.Finite := (finite_univ.subset (subset_univ _)).image _
  refine (principal (hs.insert t) (mem_insert _ _) (norm_pos_iff.mpr tn) l).mono ?_
  rintro d ⟨u,v,m,p⟩
  rw [← tile_more T d]
  refine ⟨_,_,m,?_⟩
  change center x y (d.osc.ball t) (Gauge.map d.osc.ball b) = _
  rw [← map_center]
  exact p

theorem square (sol : LocalSolve)
    (h : Cloven F γ α) (hx : x.rank = 1) (hy : y.rank = 1)
    (g : Gauge n E (Q A).W) :
    Around A fun d => ∃ b : Square n E (Q d.obj).W,
      b.g = Gauge.map d.osc.w g ∧
      b.Valid x y ((Q d.obj).incl.w γ.α) ((Q d.obj).incl.w α.α) := by
  obtain ⟨T,c,e,u,n,s⟩ := h
  refine (chart x y T n g).bind ?_
  rintro d ⟨i,j,z⟩
  refine special (t := (Q d.obj).incl.ball T.t)
    (((Q d.obj).incl.bound _).trans_lt s) _ ?_
  intro I m t
  obtain ⟨f,p,k⟩ := sol hx hy (good c e u n _) z I m t
  refine ⟨f,p,fun r l => ?_⟩
  have ok := good c e u n (Q r.obj)
  rw [← tile_more T r] at ok
  obtain ⟨b,v⟩ := k _ l ok
  have a := v.valid
  rw [tile_more, Tile.map_γ, Tile.map_α, c, e] at a
  refine ⟨b,?_,a⟩
  rw [Door.more_osc]
  exact v.left

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam
