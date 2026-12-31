module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Stub
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Steno

/-!
# Centering with a coupon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

namespace Album
variable (a : Album U v) {p q x y : Post M}

private lemma looked_bill (i) {p q y : Post M} (h : (a.s i).Funded (y i)) (f : Link v p q) :
    bill ((a.look y i).map ((a.s i).j.map (f i))) =
    bill (((f i).wr (y i)).eval) :=
  (bill_map (a.t i).scales (((a.s i).E (y i)).map _)).trans
    (bill_conj (((a.s i).read _ h).natural (f i)))

lemma looked_fleeting {x r} (u : Stub U v x r)
    {p y : Post M} (h : a.Staked y) (w : u.Pays (p.mul y)) :
    Fleeting ((read (a.look y)).map (a.draw (u.add p))) := by
  refine (u.add_wr p y w).congr' ?_
  filter_upwards [ink_read (a.look y) (a.draw (u.add p)),a.ink_draw (u.add p),
    h.funded] with i b c d
  rw [b,c]
  exact (a.looked_bill i d _).symm

lemma light_look {X : Month U a.Hearts} {y} (h : a.Staked y) (x : Light X) :
    Light ((read (a.look y)).obj X) := by
  obtain ⟨C,e⟩ := a.paid h
  obtain ⟨D,k⟩ := x
  refine ⟨|C| * D,?_⟩
  filter_upwards [e,k] with i b c
  exact (b.2 _).trans (mul_le_mul (le_abs_self C) c ((len _).nonneg _) (abs_nonneg _))

open DG Probe

variable [Db.Law] [RoofLaw]
variable {α β : Type} {x : α → Post M} {y : β → Post M} (h : a.Tight x y)

include h

lemma buckle_iso {b r} (u : Stub U v b r) {p}
    (e : p ∈ Set.range x) (f : p.mul b ∈ Set.range x)
    (k : ∀ j, u.Pays (p.mul (y j))) :
    IsIso ((night ..).map (a.draw (u.add p))) := by
  have light (p) (e : p ∈ Set.range x) : Light (a.page p) := by
    obtain ⟨j,rfl⟩ := e; exact a.light h j
  have d (p) (e : p ∈ Set.range x) : a.Displays x (a.page p).val := by
    obtain ⟨j,rfl⟩ := e; exact ⟨j,rfl⟩
  exact (a.sharp h).iso (fun j => a.paid (h.staked j)) _
    (light p e) (light _ f) (d p e) (d _ f)
    (fun j => (a.looked_fleeting u (h.staked j) (k j)).night_iso
      (a.light_look (h.staked j) (light p e)) (a.light_look (h.staked j) (light _ f)))
variable {C : Type} [Category.{0} C] [Preadditive C]

variable {ι : Type} {d : ι → ℕ}
variable (l : Letter U v C) (w : Staff U v d polar.set)
variable (xs : ∀ c p, (l.tile c).mul (w.tile p) ∈ Set.range x)

include xs

lemma buckle (p) {r r' : Region M} (u : Stub U v (w.tile p) r)
    (bx : ∀ c, l.tile c ∈ Set.range x)
    (g : ∀ᶠ i in U.f, Disjoint (r' i) (r i))
    (s : ∀ {c d} (f : c ⟶ d), ∀ᶠ i in U.f,
      Banked (v.lamp i).eye.store (r' i) (l.link f i))
    (k : ∀ c j, u.Pays ((l.tile c).mul (y j))) :
    Nonempty ((a.leaf l w).flip.obj p ⋙ night U _ ≅ a.letter l ⋙ night U _) := by
  have z (c) := a.buckle_iso h u (bx c) (xs c p) (k c)
  let n := night U a.Hearts
  change Nonempty (a.letter (l.wr (w.tile p)) ⋙ n ≅ a.letter l ⋙ n)
  refine ⟨(NatIso.ofComponents (F := a.letter l ⋙ n)
    (G := a.letter (l.wr (w.tile p)) ⋙ n) (fun c =>
      @asIso _ _ _ _ _ (z c))
    ?_).symm⟩
  intro c d f
  have e := a.draw_square (l.link f) (u.add (l.tile d))
    (u.add (l.tile c)) ((l.link f).wr (w.tile p)) (u.add_nat g (s f))
  exact ((n.map_comp ..).symm.trans (congrArg _ e)).trans (n.map_comp ..)

omit [Db.Law] [RoofLaw] in
lemma lit (c p) : Light (((a.leaf l w).obj c).obj p) := by
  obtain ⟨j,e⟩ := xs c p
  exact show Light (a.page ((l.tile c).mul (w.tile p))) from e ▸ a.light h j

lemma wide [RegionAPI] [Finite ι] [BUP.Law] [U.CI] (c)
    (k : ∀ j, Long ((a.leaf l w).obj c ⋙ read (a.look (y j)) ⋙ night U _)) :
    Long ((a.leaf l w).obj c ⋙ night U _) :=
  (a.sharp h).long (fun j => a.paid (h.staked j)) _ (a.lit h l w xs c) (fun p =>
    let ⟨j,e⟩ := xs c p; ⟨j,congrArg (fun z => (a.page z).val) e⟩) k

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
