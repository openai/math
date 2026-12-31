module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Trip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Fly
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Assemble
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ClockRead

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Bearing
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Umbra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-!
# Rising costs over a rack
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open CategoryTheory FundamentalCurve Pairing Measured

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

open Lift Forms Sites

attribute [local instance low] InnerProductSpace.complexToReal

variable {D : Display k} {V : Type} {U : Setup D V}
  {y : D.Obj (Opposite.op (K.A (K.ord n)))}
  (hy : Metering.Airfield (K := K) (n := n) U y)
  (F : (K.g.stage (K.ord n).c).Mill y)

open PrimeSpectrum

/-- Initial action on the whole rack. -/
abbrev engine := X.read.comp F.bg

variable {X F} [AddCommGroup V] [Module ℝ V] [Lattice V] [U.Good]
  (t : X.Trip (X.engine F))
lemma exact' {Y Z : D.Test} (f : Y ⟶ Z) : (U.dec Z).push (baseMap f).unop = U.dec Y :=
  Setup.Good.exact f

include hy

lemma Trip.units (h : X.Law) :
    ∀ x ∈ (U.dec F.rack.whole).denom, IsUnit (t.e x) := by
  rw [← exact' (U := U) F.load]
  rintro x ⟨z,hz,hx⟩
  apply isUnit_of_dvd_unit (map_dvd t.e.hom hx)
  apply t.unit
  change IsUnit (X.read (F.bg (coeff (baseMap F.load) z)))
  rw [F.eq]
  rw [Setup.Good.denom] at hz
  obtain ⟨s,hs⟩ := Orders.Denom.exists_support hz
  obtain ⟨_,hc,hw⟩ := hy.visible s
  exact h.unit _ hc (fun p hp => (hw p hp).unit hs)

variable [HaveComponent k] [ClockRead k] (hh : X.Horizon)
include hh

lemma sees [Scores.Play X.d X.s] :
    (U.dec F.rack.whole).Sees (X.gauge (X.engine F)) := by
  obtain ⟨C,hC,b⟩ := hy.banner
  rw [← exact' (U := U) F.load]
  intro z m hm
  obtain ⟨_,⟨c,hc,rfl⟩,x,rfl,hx⟩ := (hC.push (baseMap F.load).unop _ _).mp hm
  refine ClockRead.continuous (F.rack.closed _) (hh.strong _) ?_ z hx
  refine Set.infinite_univ.mono (fun j _ => ?_)
  obtain ⟨u,hu,i,U,δ,ho,hn,hd,hδ⟩ := b _ hc j
  refine ⟨coeff (baseMap F.load) u, ?_,
    hh.dawn F.bg (fun _ => rfl) i ho hn hd ?_⟩
  · rw [Component.locus_map,← preimage_basicOpen]
    exact fun _ he => hu he
  · rw [F.eq]
    exact hδ

lemma Trip.wide (h : X.Law) (M : t.L.Measurement) :
    Wide (U.dec F.rack.whole) (t.e ≫ M.A.inc ⊤) := by
  have := h.play
  obtain ⟨c,hc,hsize⟩ := (t.roam t.rt).weighs
  refine M.wide (F.rack.closed _) (t.units hy h)
    ((sees hy (F := F) hh).mono (inv_pos.mpr hc) (fun x => ?_)) _
  rw [← mul_le_mul_iff_right₀ hc,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  exact (mul_le_mul_of_nonneg_left (t.size ..).le hc.le).trans (hsize _)

lemma Trip.wideAt (h : X.Law) (M : t.L.Measurement)
    {Z : D.Test} {f : Z ⟶ F.rack.whole} {a}
    (hf : IsPrincipal (baseMap f) a)
    {l : Z.base.unop ⟶ t.R} (e : (baseMap f).unop ≫ l = t.e) :
    Wide (U.dec Z) (l ≫ M.A.inc ⊤) ∧
      ∀ x ∈ (U.dec Z).denom, IsUnit (l x) := by
  rw [← exact' (U := U) f]
  refine ⟨(t.wide hy hh h M).openWide hf (by rw [← Category.assoc,← e];rfl),?_⟩
  rintro x ⟨z,hz,hx⟩
  apply isUnit_of_dvd_unit (map_dvd l.hom hx)
  change IsUnit (((baseMap f).unop ≫ l) z)
  rw [e]
  exact t.units hy h _ hz

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

/-! ## Common anchors on a trip -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open CategoryTheory FundamentalCurve Pairing Measured

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

open Lift Forms Sites

attribute [local instance low] InnerProductSpace.complexToReal

variable {D : Display k} {V : Type} {U : Setup D V}
  {y : D.Obj (Opposite.op (K.A (K.ord n)))}
  (hy : Metering.Airfield (K := K) (n := n) U y)
  (F : (K.g.stage (K.ord n).c).Mill y)

variable {X F}

abbrev Plan (K : Kit k) (i : Fin n) :=
  K.g.Plan (((K.ord n).c.coord i).toOne)

abbrev alpha {i : Fin n} (r : Plan K i) : K.A (K.ord 1) ⟶ K.A (K.ord n) :=
  CommAlgCat.ofHom (K.g.map r)

variable (h : X.Law) (v : K.Valid)
include h

lemma chart_row (p) (x) :
    X.chart ((K.g.stage _).rowMap p x) =
      X.d.move (X.relabel ((K.g.stage _).rowMove p)) (X.chart x) :=
  h.move ((K.g.stage _).toBackdrop x) ((K.g.stage _).rowMove p)

include v

lemma tracks_row {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] X.d.R}
    {i} {l : K.A (K.ord n) ⟶ R} (p)
    (hl : ∀ x, ρ (l x) = X.chart ((K.g.stage _).rowMap p x)) (r : Plan K i) :
    X.Tracks ρ i (alpha r ≫ l) := by
  refine ⟨X.relabel ((K.g.stage _).rowMove p) *
    X.relabel ((K.g.subst _).wireMove r), fun x => ?_⟩
  change ρ (l (K.g.map r x)) = _
  rw [hl,chart_row h,h.chart_map v,X.d.move_mul]

variable (t : X.Trip (X.engine F))
include hy
open Cardinal

lemma Trip.fresh (G : Finset t.G) :
    ∃ f : F.rack.whole ⟶ ⟨_,y⟩,
      ∀ g ∈ G, ∀ i (r : Plan K i),
        X.Tracks (t.run g) i (alpha r ≫ (baseMap f).unop ≫ t.e) := by
  choose J hc hd using fun g => (t.roam g).fresh
  have c := Set.countable_iUnion (fun g : G => hc g)
  obtain ⟨p,hp⟩ := (K.g.stage _).row_avoiding _
    ((mk_le_aleph0_iff.mpr c).trans_lt (aleph0_le_continuum.trans_lt K.g.pool.large))
  obtain ⟨f,hf⟩ := hy.row p
  refine ⟨F.load ≫ f, fun g hg i r => tracks_row h v p (fun x => ?_) r⟩
  let z := coeff (baseMap (F.load ≫ f)) x
  have e : X.engine F z = X.chart ((K.g.stage _).rowMap p x) := by
    unfold z
    rw [baseMap_comp]
    change X.read (F.bg (coeff (baseMap F.load) (coeff (baseMap f) x))) = _
    rw [F.eq,hf]
    rfl
  obtain ⟨I,hI⟩ := x.cover
  refine (hd g (I.map p.emb) ?_ z (e.symm ▸ h.chart_supp
    ((K.g.stage _).rowMap_mem hI p))).trans e
  refine Set.disjoint_left.mpr (fun j hj hm => ?_)
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  exact hp i (Set.mem_iUnion.mpr ⟨⟨g,hg⟩,hm⟩)

open Filter Topology

namespace Trip
variable [Points k] {m : Metering K}

variable {o : K.V n →ₗ[ℝ] Γₘ U.family.O}
  (ho : m.Placements (n := n) U y o)
include ho

lemma qualified (g) : ∀ i, ∃ f, X.Tracks (t.run g) i f := by
  obtain ⟨f,hf⟩ := t.fresh hy h v ({g})
  exact fun i => ⟨_,hf _ (Finset.mem_singleton_self g) i (ho i).choose⟩

variable [HaveOmega k]
  (A : ∀ g, X.Anchor m (t.run g))

lemma in_tune (G : Finset t.G) (i : Fin n) (x) :
    ∃ z : Symbol (U.dec F.rack.whole),
      z.realize = U.family.atO o _ (Legs.single ℝ i x) ∧
      ∀ g ∈ G, Tendsto (fun l => (t.L.q g).of (Phi.map t.e (z l))) atTop
        (𝓝 ((A g).j (Legs.single ℝ i x))) := by
  obtain ⟨r,hr⟩ := ho i
  obtain ⟨w,hw,z,hz,e⟩ := hr x
  obtain ⟨f,hf⟩ := t.fresh hy h v G
  exact ⟨Symbol.map (U.family.hom f) z, by rw [← Deco.Hom.omap_symbol,hz,U.family.atO_nat],
    fun g hg => ((A g).tendsto (hf _ hg i r) hw).congr (fun j => by
      rw [Symbol.map_apply,e,← Phi.map_comp,← Phi.map_comp,← Category.assoc];rfl)⟩

def pins (g) : K.V n →ₗᵢ[ℝ] (t.L.q g).H := (A g).j

variable [Points.HeightAPI k]

lemma compatible {g} (r : t.L.S.Reach t.L.rt g) (x : K.V n) :
    t.L.descend g (t.pins A t.L.rt x) = t.pins A g x := by
  classical
  rw [← Legs.sum_single ℝ x,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨z,_,e⟩ := t.in_tune hy h v ho A {t.L.rt,g} i (x i)
  exact tendsto_nhds_unique
    ((((t.L.descend g).continuous.tendsto _).comp (e t.L.rt (by simp))).congr
      (fun j => t.L.descend_of r _))
    (e g (by simp))

variable [Uncountable k] [RatPSD.StepAction]
  (M : t.L.Measurement)

lemma aligned (wd : Wide (U.dec F.rack.whole) (t.e ≫ M.A.inc ⊤)) (x : K.V n) :
    M.T.read wd (U.family.atO o _ x) =
      M.hear ⊤ (t.pins A t.L.rt x) := by
  rw [← Legs.sum_single ℝ x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨z,hz,e⟩ := t.in_tune hy h v ho A {t.L.rt} i (x i)
  rw [← hz,M.T.read_symbol]
  refine tendsto_nhds_unique (M.T.tendsto_symbol wd z)
    ((((M.hear ⊤).continuous.tendsto _).comp (e _ (by simp))).congr (fun j => ?_))
  rw [Function.comp_apply,M.hear_of,← Phi.map_comp]
  rfl

omit h in
lemma bearing (i : X.Infra m)
    (wd : Wide (U.dec F.rack.whole) (t.e ≫ M.A.inc ⊤)) :
    ∃ B : Setup.Bearing (wtT (n := n) K.H.quat) t.L (X.umbra m),
      ∀ x, M.T.read wd (U.family.atO o _ x) = M.hear ⊤ (B.j t.L.rt x) := by
  have q := t.qualified hy i.law v ho
  let A g := (i.detection _ (t.rat g) t.many (q g)).some
  let s g : X.Seat m := ⟨_,_,t.rat g,t.many,q g,A g⟩
  have : Nonempty (X.Seat m) := ⟨s t.rt⟩
  exact ⟨⟨t.pins A, t.compatible hy i.law v ho A,
      (X.umbra_lipschitz m).continuous, X.umbra_detects m, fun g _ _ h _ => umbra_le (s g) h⟩,
    t.aligned hy i.law v ho A M wd⟩

end Trip
end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
