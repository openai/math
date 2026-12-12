module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SiteTower

/-!
# Compact objects

A sheaf is compact here if every covering family admits a finite subcover.
One need only quantify over families of charts. The file includes the
additional test for compactness of a chart sheaf using just chart maps.

This compactness is topological (usually called quasi-compactness) and
should not be confused with categorical compactness via filtered colimits.

The second part gives an application to verifying the compactness field
of a tower presentation: use compactness at the tip and descent for
finite covers.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}

/-- A chart section of a sheaf. -/
structure Sh.Chart (U : Sh S) where
  obj : S.Obj
  map : U.sheets.Sec obj

/-- Compactness via covers by charts. -/
def Sh.Compact (U : Sh S) : Prop :=
  ∀ (r : U.Chart → Prop),
    (∀ p (x : U p), ∃ c, r c ∧ ∃ y, c.map p y = x) →
    ∃ (n : ℕ) (c : Fin n → U.Chart), (∀ i, r (c i)) ∧
      (∀ p (x : U p), ∃ i y, (c i).map p y = x)

namespace Sh

variable {U : Sh S} {V : Sh S} {ι : Sort*}

/-- If a property from the family holds on a chart neighborhood of every
point, then a finite subfamily of properties covers the points. -/
theorem Compact.finite_of_local (h : U.Compact) (r : ι → ∀ p, U p → Prop)
    (loc : ∀ p (x : U p), ∃ (c : U.Chart) (y : S.ptOver c.obj p),
      c.map p y = x ∧ ∃ i, ∀ q z, r i q (c.map q z)) :
    ∃ (n : ℕ) (g : Fin n → ι), ∀ p (x : U p), ∃ j, r (g j) p x := by
  obtain ⟨n, c, hc, e⟩ := h (fun c => ∃ i, ∀ q z, r i q (c.map q z)) (by
    intro p x
    obtain ⟨c, y, rfl, e⟩ := loc p x
    exact ⟨c, e, y, rfl⟩)
  choose g hg using hc
  refine ⟨n, g, fun p x => ?_⟩
  obtain ⟨j, y, rfl⟩ := e p x
  exact ⟨j, hg j p y⟩

theorem exists_chart (p) (x : U p) :
    ∃ (c : U.Chart) (y : S.ptOver c.obj p), c.map p y = x := by
  obtain ⟨W, y, s, hs, rfl⟩ := U.sheets.exists_good x
  exact ⟨⟨W, U.sheets.mkSec s hs⟩, y, rfl⟩

/-- Arbitrary covering families have finite subcovers. -/
theorem Compact.finite_subcover (h : U.Compact) {W : ι → Sh S}
    (f : ∀ i, (W i).Hom U) (hf : ∀ p x, ∃ i y, f i p y = x) :
    ∃ (n : ℕ) (g : Fin n → ι), ∀ p x, ∃ j y, f (g j) p y = x := by
  apply h.finite_of_local (fun i p x => ∃ y, f i p y = x)
  intro p x
  obtain ⟨i, y, rfl⟩ := hf p x
  obtain ⟨c, z, rfl⟩ := exists_chart p y
  exact ⟨⟨c.obj, (f i).comp c.map⟩, z, rfl, i, fun _ _ => ⟨_, rfl⟩⟩

theorem Compact.image (h : U.Compact) (f : U.Hom V)
    (hf : ∀ p, Function.Surjective (f p)) : V.Compact := by
  intro r hr
  obtain ⟨n, g, hg⟩ := h.finite_of_local
      (fun c : {c // r c} => fun p x => ∃ y, c.val.map p y = f p x) (by
    intro p x
    obtain ⟨c, hc, y, e⟩ := hr p (f p x)
    obtain ⟨W, z, i, rfl, s, hs, rfl⟩ := U.sheets.exists_good_over y x
    obtain ⟨T, w, j, rfl, hw⟩ := V.sheets.local_eq (c.map.good.res i) (f.map hs) z e
    exact ⟨⟨T, U.sheets.mkSec _ (hs.res j)⟩, w, rfl, ⟨c, hc⟩, fun q z => ⟨_, hw q z⟩⟩)
  refine ⟨n, fun j => (g j).val, fun j => (g j).property, fun p x => ?_⟩
  obtain ⟨x, rfl⟩ := hf p x
  exact hg p x

end Sh

universe u

/-- Chart compactness can be tested using families of arrows of charts,
indexed by a type in the site universe. -/
theorem Site.compact_yon_iff (S : Site.{u}) (U : S.Obj) :
    (S.yon U).Compact ↔
    ∀ {ι : Type u} (V : ι → S.Obj) (f : ∀ i, V i ⟶ U),
      (∀ p x, ∃ i y, S.map (f i) p y = x) →
      ∃ (n : ℕ) (g : Fin n → ι), ∀ p x, ∃ j y, S.map (f (g j)) p y = x := by
  constructor
  · intro h ι V f hf
    exact h.finite_subcover (fun i => S.yonMap (f i)) hf
  · intro h r hr
    let ι := {x : Σ V, V ⟶ U // ∃ c, r c ∧ ∀ p y, ∃ z, c.map p z = S.map x.2 p y}
    obtain ⟨n, g, e⟩ := h (fun i : ι => i.val.1) (fun i => i.val.2) (by
      intro p x
      obtain ⟨c, hc, y, rfl⟩ := hr p x
      obtain ⟨V, z, k, rfl, f, hf⟩ := c.map.good p y
      have w q t : c.map q (S.map k q t) = S.map f q t := congrFun (congrFun hf.symm q) t
      exact ⟨⟨⟨V, f⟩, c, hc, fun q t => ⟨_, w q t⟩⟩, z, (w p z).symm⟩)
    choose c hc he using fun j => (g j).property
    refine ⟨n, c, hc, fun p x => ?_⟩
    obtain ⟨j, y, rfl⟩ := e p x
    exact ⟨j, he j p y⟩

namespace Sh.Piece

variable {R : Site} {T : Site} {f : Geom T S} {g : Geom R T} {k : Geom R S} {U : Sh S} {V : Sh T}

/-- Pull a piece to an additional site. -/
def extend (a : Piece f U V) (h : f.comp g = k) :
    (g.pullSh V).Hom (k.pullSh U) :=
  (h ▸ a.trans (canonical g V) : Piece k U (g.pullSh V)).hom

theorem total_extend (a : Piece f U V) (h : f.comp g = k) (p : R.pt) (x : V (g p)) :
    a.total ⟨_, x⟩ = ⟨_, a.extend h p x⟩ := by
  subst k; rfl

end Sh.Piece

namespace SiteTower

open Sh

variable {I : Type*} [Preorder I] (D : SiteTower I)
variable {i : I} {U : Sh (D.obj i)} {N : ∀ {j}, i ≤ j → Type*}
    {V : ∀ {j} {h : i ≤ j}, N h → Sh (D.obj j)}

theorem _root_.OAI.NumberTheory.Transcendence.Sh.exists_total_eq {S : Site} (U : Sh S) {p q : S.pt}
    (x : U p) (h : p = q) :
    ∃ y : U q, (⟨p, x⟩ : U.Total) = ⟨q, y⟩ := by
  subst q; exact ⟨x, rfl⟩

theorem step_proj_pt {j} (h : i ≤ j) (p : D.tip.pt) :
    D.step h (D.proj j p) = D.proj i p :=
  congrArg (fun f => f.pt p) (D.step_proj h)

theorem step_trans_pt {j k} (h : i ≤ j) (e : j ≤ k) (p : (D.obj k).pt) :
    D.step (h.trans e) p = D.step h (D.step e p) :=
  congrArg (fun f => f.pt p) (D.step_trans h e)

variable [IsDirectedOrder I]

/-- Criterion for `Presentation.compact`, in terms of:
* tip compactness of `U`;
* closure of `N` under pulling forward to later stages;
* descent for a finite family of neighborhoods at one stage `j` covering
  `U` on the image of `proj j`: then they cover on the image of `step`
  for some later stage.
-/
theorem compact_of_tip (map : ∀ {j} {h : i ≤ j} (s : N h), Piece (D.step h) U (V s))
    (tip : ((D.proj i).pullSh U).Compact)
    (advance : ∀ {j k} {h : i ≤ j} (e : j ≤ k) (s : N h),
      ∃ (t : N (h.trans e)) (c : Piece (D.step e) (V s) (V t)),
        (∀ z, (map s).total (c.total z) = (map t).total z) ∧
        (∀ p, Function.Surjective (c.app p)))
    (descend : ∀ {j} {h : i ≤ j} {n} (t : Fin n → N h),
      (∀ q x, ∃ l y, (map (t l)).app (D.proj j q) y = x) →
      ∃ (k : I) (e : j ≤ k), ∀ p x, ∃ l y, (map (t l)).app (D.step e p) y = x)
    -- Conclusion: the `compact` field.
    {j₀} (h₀ : i ≤ j₀) (r : ∀ {j} {h : i ≤ j}, N h → Prop)
      (stable : ∀ {j k} {h : i ≤ j} (e : j ≤ k)
        (s : N h) (t : N (h.trans e)) (c : Piece (D.step e) (V s) (V t)),
        (∀ z, (map s).total (c.total z) = (map t).total z) → r s → r t)
      (cover : ∀ (p : D.tip.pt) (x : U (D.proj i p)),
        ∃ (j : I) (h : i ≤ j) (s : N h) (y : V s (D.proj j p)),
          r s ∧ (map s).total ⟨_, y⟩ = ⟨_, x⟩) :
    ∃ (k : I) (e : j₀ ≤ k) (n : ℕ) (t : Fin n → N (h₀.trans e)),
      (∀ l, r (t l)) ∧
      (∀ (p : (D.obj k).pt) (x : U (D.step (h₀.trans e) p)),
        ∃ l y, (map (t l)).app p y = x) := by
  let α := Σ j : {j // i ≤ j}, {s : N j.property // r s}
  -- Take finitely many neighborhoods covering at the tip.
  obtain ⟨n, g, hg⟩ := tip.finite_subcover
    (fun a : α => (map a.2.1).extend (D.step_proj a.1.2)) (by
      intro p x
      obtain ⟨j, h, s, y, hr, he⟩ := cover p x
      exact ⟨⟨⟨j, h⟩, s, hr⟩, y,
        eq_of_heq (Sigma.mk.inj (((map s).total_extend (D.step_proj h) p y).symm.trans he)).2⟩)
  -- Advance them to stage `j`.
  have : Nonempty I := ⟨i⟩
  obtain ⟨j, hj⟩ := ((Set.finite_range (fun l => (g l).1.1)).insert j₀).bddAbove
  have e (l) : (g l).1.1 ≤ j := hj (Set.mem_insert_of_mem _ ⟨l, rfl⟩)
  have h₀j : j₀ ≤ j := hj (Set.mem_insert _ _)
  choose s c hc hs using fun l => advance (e l) (g l).2.1
  -- Obtain `k ≥ j` witnessing that this family covers.
  obtain ⟨k, z, hk⟩ := descend (h := h₀.trans h₀j) s (by
    intro q x
    obtain ⟨x', hx'⟩ := U.exists_total_eq x (D.step_proj_pt _ q)
    obtain ⟨l, y, rfl⟩ := hg q x'
    obtain ⟨y', hy'⟩ := (V (g l).2.1).exists_total_eq y (D.step_proj_pt (e l) q).symm
    obtain ⟨w, rfl⟩ := hs l _ y'
    have H := (hc l ⟨_, w⟩).symm.trans
      ((congrArg (map _).total hy'.symm).trans
        (((map _).total_extend (D.step_proj _) q y).trans hx'.symm))
    exact ⟨l, w, eq_of_heq (Sigma.mk.inj H).2⟩)
  -- Thus advancing again to `k` gives the desired finite family.
  choose t d hd ht using fun l => advance z (s l)
  refine ⟨k, h₀j.trans z, n, t, fun l =>
    stable z _ _ _ (hd l) (stable (e l) _ _ _ (hc l) (g l).2.2), fun p x => ?_⟩
  obtain ⟨x', hx'⟩ := U.exists_total_eq x (D.step_trans_pt (h₀.trans h₀j) z p)
  obtain ⟨l, y, rfl⟩ := hk p x'
  obtain ⟨w, rfl⟩ := ht l p y
  have H := (hd l ⟨_, w⟩).symm.trans hx'.symm
  exact ⟨l, w, eq_of_heq (Sigma.mk.inj H).2⟩

end SiteTower
end OAI.NumberTheory.Transcendence
