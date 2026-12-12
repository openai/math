module

public import OAI.NumberTheory.Transcendence.Geo.Log.ResidueRow
public import OAI.NumberTheory.Transcendence.Geo.Log.WeightSh
public import OAI.NumberTheory.Transcendence.Geo.Log.HolSpace
public import OAI.NumberTheory.Transcendence.Geo.Topos.FiberSeq
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Partition

/-! # Sheaf property of residue -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogResidue

attribute [local irreducible] Diff.hol Diff.cdga

open Filter Topology CategoryTheory Analytic

variable {X Y : PlotCat.{0} .hol} {P : PrelogSh (HolSheaf X)}
  {ι : Type} [LinearOrder ι]
  (hp : P.IsLog) {m : ℤ}

abbrev grSh (P : PrelogSh (HolSheaf X)) (m : ℤ) :=
  ((DiffSh.hol P).weight m).subquot ((DiffSh.hol P).weight (m-1))

abbrev ordShiftSh (X : PlotCat.{0} .hol) (m : ℤ) :=
  (holDiff X).cdga.cx.shift (-m)

abbrev fan (f : Y ⟶ X) (q : Y) : HolRing.Hom (HolOs (f q)) (HolOs q) :=
  HolOs.pull f (f.regAt q)

variable (z : ∀ p : X, ι → (P.stalk p).M)

/-- Choose arbitrary generators chartwise. -/
structure Charts : Prop where
  free (p) : (P.stalk p).IsFreeChart (z p)
  loc (p) : ∃ y : ι → P.Raw, (∀ i, P.sheets.RegAt p (y i)) ∧
    ∀ᶠ x in 𝓝 p, ∀ i, ∃ u, IsUnit ((P.stalk x).α u) ∧ z x i = u * y i x

lemma map_tag (hc : Charts z) (t : Index ι m) (i) :
    ((ordShiftSh X m).sheets i).Map ((grSh P m).sheets i)
      (fun p => (tag (hp p) (z p) t).f i) := by
  let D := DiffSh.hol P
  let W := D.weight
  have hi : (holDiff X).cdga.sheets.Map D.cdga.sheets (fun p => (incl (hp p)).f) := by
    rw [← Geom.pull_id (holDiff X).cdga.sheets]
    exact (DiffSh.allows_hol (fun _ => (HolRing.Hom.id _).isHom)
      (PrelogSh.fromUnits hp (.id _))).map.map
  refine Sheets.map_of_regAt fun p x hx => ?_
  obtain ⟨y, hy, he⟩ := hc.loc p
  let a (q) (j) := y j q
  have hw (l) : D.cdga.sheets.RegAt p (fun q => (D.stalk q).word (a q) l) := by
    induction l with
    | nil => exact Sheets.regAt_one _ _
    | cons j _ h => exact (D.map_Dlog.regAt (hy j)).mul h
  have h : ((W m).cx.sheets i).RegAt p
      (fun q => (mark (hp q) (a q) t).f i (x q)) := by
    refine ((W m).ι.map i).reflect_regAt (.of_forall fun _ => Subtype.val_injective) ?_
    refine (D.cdga.map_piece_val i).reflect_regAt (.of_forall fun _ => GA.Piece.val_injective) ?_
    exact (hw (lst t)).mul (hi.regAt (((holDiff X).cdga.map_piece_val _).regAt hx))
  refine ((((W m).πsq (W (m-1))).map i).regAt h).congr ?_
  exact he.mono fun q hq => congrArg (fun v => v.f i (x q))
    (tag_congr (hp q) (z q) t (a q) (fun j _ => hq j)).symm

private lemma descend {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
    [∀ q, AddCommGroup (B q)] [∀ q, AddCommGroup (C q)]
    {a : Sheets A} {b : Sheets B} [b.Additive] {c : Sheets C} [c.Additive]
    {J : Type} (v : J → ∀ q, A q → B q) (u : ∀ q, B q →+ C q)
    (hv : ∀ j, a.Map b (v j))
    (hu : ∀ j, a.Map c (fun q x => u q (v j q x)))
    (gen : ∀ q (p : B q → Prop), p 0 → (∀ x y, p x → p y → p (x+y)) →
      (∀ j x, p (v j q x)) → ∀ x, p x) :
    b.Map c (fun q => u q) := by
  rw [Sheets.map_iff_coact]
  intro q
  refine gen q (fun x => c.coact q (u q x) = Site.G.mapAddHom u (b.coact q x)) ?_ ?_ ?_
  · simp
  · intro x y h k; rw [map_add, Sheets.coact_add, h, k, Sheets.coact_add, map_add]
  · intro j x
    change c.coact q (u q (v j q x)) =
      Site.G.map (fun r => u r) (b.coact q (v j q x))
    rw [(hv j).coact, Site.G.map_map]
    exact (hu j).coact q x

lemma map_row (hc : Charts z) (t : Index ι m) (f : Y ⟶ X)
    (u : ∀ q, (grSh P m).stalk (f q) ⟶ₖ (ordShiftSh Y m).stalk q)
    (hu : ∀ q, Row (hp _) (z (f q)) t (fan f q) (u q))
    (i : ℤ) :
    ((PlotCat.holSites.map f).pullSheets ((grSh P m).sheets i)).Map
      ((ordShiftSh Y m).sheets i) (fun q => (u q).f i) := by
  have := (PlotCat.holSites.map f).pull_additive ((grSh P m).sheets i)
  refine descend (a := (PlotCat.holSites.map f).pullSheets ((ordShiftSh X m).sheets i))
    (b := (PlotCat.holSites.map f).pullSheets ((grSh P m).sheets i))
    (c := (ordShiftSh Y m).sheets i)
    (fun (r : Index ι m) q => (tag (hp (f q)) (z _) r).f i) (fun q => (u q).f i)
    (fun r => (PlotCat.holSites.map f).pull_map (map_tag hp z hc r i)) ?_
    (fun q => tag_induction (m := m) (i := i) (hp _) _ (hc.free (f q)))
  intro r
  erw [funext fun q => funext (@hu q i r)]
  split
  · exact f.holSpace.allows.map.cx.map _
  · intro _ _ _; exact Sheets.good_zero _ _

variable {Y : Index ι m → PlotCat.{0} .hol}

structure Targets (f : ∀ t, Y t ⟶ X) : Prop where
  charts : Charts z
  face (t) (q) : Face (z (f t q)) t (fan (f t) q)
  inj (t) : Function.Injective (f t)
  dead (p) (r) : p ∉ Set.range (f r) → ∃ j ∈ r.val, IsUnit ((P.stalk p).α (z p j))

namespace Targets

variable {z} [Finite ι] {f : ∀ t, Y t ⟶ X} (h : Targets z f)

attribute [local irreducible] CDGA.cx

include h in
lemma exists_map (t) (q) :
    ∃ u : (grSh P m).stalk (f t q) ⟶ₖ (ordShiftSh (Y t) m).stalk q,
      Row (hp (f t q)) (z (f t q)) t (fan (f t) q) u :=
  exists_row (hp (f t q)) (h.charts.free _) (h.face t q)

def map (t) : (grSh P m).Arrow (ordShiftSh (Y t) m) where
  base := PlotCat.holSites.map (f t)
  app q := (h.exists_map hp t q).choose
  map := map_row hp z h.charts t (f t)
    (fun q => (h.exists_map hp t q).choose)
    (fun q => (h.exists_map hp t q).choose_spec)

lemma row (t) (q) : Row (hp _) (z (f t q)) t (fan (f t) q)
    ((h.map hp t).appAt (q := q) rfl) :=
  (h.exists_map hp t q).choose_spec

open CxSh.Arrow

lemma partition : Partition (h.map hp) := by
  intro (p : X) i
  refine block_bijective (hp p) (h.charts.free p) (m := m)
    (fun k : FiberIndex (h.map hp) p => k.1) ?_
    (fun k => (fiberMap (h.map hp) p k).f i) ?_ ?_
  · rintro ⟨t,q,hq⟩ ⟨r,q',hq'⟩ (e : t = r)
    subst r
    obtain rfl : q = q' := h.inj t (hq.trans hq'.symm)
    rfl
  · rintro ⟨t,q,rfl⟩
    exact Row.diagonal (h.row hp t q) (h.face t q) i
  · intro r hr
    apply h.dead
    rintro ⟨q, e⟩
    exact hr ⟨⟨r, q, e⟩, rfl⟩

end Targets

end OAI.NumberTheory.Transcendence.LogResidue
