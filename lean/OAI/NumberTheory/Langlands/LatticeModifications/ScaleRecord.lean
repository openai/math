module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRedeem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Paper.Sketch

/-!
# Record of a price at a rig

Also: transport of vertical discrepancies along shipment legs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab _root_.Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}


namespace ChartBook


variable {X : A.Rig}

set_option backward.isDefEq.respectTransparency.types false in
/-- A finite record of a price. Arbitrary off sufficiently high rigs; see
`recorded` for how the linear lifts encode germs. It's convenient that
these also land in the box office, i.e. are finite sums of chips. -/
def record (x : b.shelf.Active X) : b.Prices →ₗ[ℂ] Meter (b.q X) → ℂ :=
  Classical.epsilon (fun family :
      (Y : A.Rig) → b.shelf.Active Y → b.Prices →ₗ[ℂ] Meter (b.q Y) → ℂ =>
    (∀ Y y u, family Y y u ∈ boxOffice (b.q Y)) ∧
    ∀ u ∈ b.purse, u = ((fun s => family s.rig s.active u s.meter) : b.Spot → ℂ)) X x

def recites (u : b.Prices) (s : b.Spot) := record s.active u s.meter

private lemma records (b : A.ChartBook σ) :
    (∀ {Y} (y : b.shelf.Active Y) (u), record y u ∈ boxOffice (b.q Y)) ∧
    ∀ u ∈ b.purse, u = recites u := by
  suffices hex : ∃ family : (Y : A.Rig) → b.shelf.Active Y → b.Prices →ₗ[ℂ] Meter (b.q Y) → ℂ,
      (∀ Y y u, family Y y u ∈ boxOffice (b.q Y)) ∧
      ∀ u ∈ b.purse, u = ((fun s => family s.rig s.active u s.meter) : b.Spot → ℂ) from
    Classical.epsilon_spec hex
  let f : (b.Spot → ℂ) →ₗ[ℂ] b.Prices :=
    ⟨⟨fun u => u,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨g,fg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr fun u => by
    induction u using Germ.inductionOn with | _ s => exact ⟨s,rfl⟩)
  choose l hl using fun Y =>
    (LinearMap.id (R := ℂ) (M := boxOffice (b.q Y))).exists_extend
  refine ⟨fun Y y => (boxOffice _).subtype ∘ₗ l Y ∘ₗ
    (LinearMap.pi fun m => LinearMap.proj (⟨Y,y,m⟩ : b.Spot)) ∘ₗ g,
    fun _ _ _ => Subtype.property _, ?_⟩
  intro u hu
  have e : u = g u := (LinearMap.congr_fun fg u).symm
  refine e.trans (Germ.coe_eq.mpr ((in_season _).mpr ?_))
  filter_upwards [hu.1 _ e] with Y h y m
  exact congrArg (fun v : boxOffice (b.q Y) => v.1 m)
    (LinearMap.congr_fun (hl Y) ⟨_,h y⟩).symm

lemma recorded {u : b.Prices} (hu : u ∈ b.purse) :
    u = recites u := (records b).2 u hu

lemma record_mem (x : b.shelf.Active X) (u) :
    record x u ∈ boxOffice (b.q X) := (records b).1 x u

/-- The full polynomial answer on the vertical prices, given a testing
sheet (such as a receipt from a finite apparatus, or a limit). -/
def checkOut (x : b.shelf.Active X) (w : Paper (b.q X)) :
    b.Prices →ₗ[ℂ] (b.q X).desk.Poly where
  toFun u := w.sketch (record x u)
  map_add' _ _ := by rw [map_add,w.sketch_add (record_mem x _) (record_mem x _)]
  map_smul' _ _ := by rw [map_smul,w.sketch_smul _ (record_mem x _)]; rfl

lemma checked (x : b.shelf.Active X) (w : Paper (b.q X)) (u) (L : (b.q X).desk.Poly →ₗ[ℂ] ℂ) :
    L (checkOut x w u) = record x u (w.meter L) :=
  w.sketches (record_mem x u) L

/-- Prices whose redemption is read on this rig for every valid matinee. -/
def ripe (x : b.shelf.Active X) : Submodule ℂ b.Prices where
  carrier := {u | ∀ ⦃F : Matinee b⦄ (v : F.Valid), v.redeem u = v.kiosk x (record x u)}
  zero_mem' := fun {_} _ => by rw [map_zero,map_zero,map_zero]
  add_mem' h k := fun {_} v => by rw [map_add,h v,k v,map_add,map_add]
  smul_mem' _ _ h := fun {_} v => by rw [map_smul,h v,map_smul,map_smul]

lemma ripening (s : b.Scaffold) {u} (hu : u ∈ b.purse) :
    ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X, u ∈ ripe x := by
  filter_upwards [redemption s (recites u) (by rwa [← recorded hu])] with X h x _ v
  exact (congrArg v.redeem (recorded hu)).trans (h x v)

end ChartBook
open ChartBook

lemma Quote.Leg.paidMore_after {X X' Y} {x : b.shelf.Active X} {x' : b.shelf.Active X'}
    {y : d.shelf.Active Y} (j : Freighter f x' y) (i : Freighter (.refl ..) x x') (r) :
    (j.after i).paidMore r = j.paidMore (i.paidMore r) :=
  funext fun m => congrArg r (j.meter_after i m)

lemma Freight.Settles.square (sb : b.Scaffold)
    {p : Freight b d f} (pg : p.Good)
    {s t} (h : p.Settles s t) (l : (localRoute b).Settles s s) :
    ∀ᶠ z : A.Rig × B.Rig in atTop ×ˢ atTop,
      ∀ {x : b.shelf.Active z.1} {y : d.shelf.Active z.2}
        (i : Freighter f x y), p.ships i → snapshot t y = i.paidMore (snapshot s x) := by
  have := sb.ample
  obtain ⟨X,x,hx,hy⟩ := (sb.active.and (l.more.and h.more)).exists
  filter_upwards [((sb.reserved x).and hx).prod_mk hy] with z H x' y i hi
  obtain ⟨k,g⟩ := H.1.1 x'
  rw [H.1.2 k g,← i.paidMore_after k]
  exact H.2 (i.after k) (pg.pre g hi)

theorem Freight.Carries.square (sb : b.Scaffold)
    {p : Freight b d f} (pg : p.Good)
    {u v} (h : p.Carries u v) (hu : u ∈ b.purse) :
    ∀ᶠ z : A.Rig × B.Rig in atTop ×ˢ atTop,
      ∀ {x : b.shelf.Active z.1} {y : d.shelf.Active z.2}
        (i : Freighter f x y), p.ships i → record y v = i.paidMore (record x u) := by
  have hv := h.purse pg sb hu
  have l : (localRoute b).Carries (recites u) (recites u) := by
    rw [← recorded hu]; exact hu.2
  rw [recorded hu,recorded hv] at h
  exact h.settles.square sb pg l.settles

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Desk

lemma Hom.correct {P Q : Desk} (f : P.Hom Q) {s t a}
    (h : P.Blend s t 1 (P.whole a)) :
    Q.Blend (f.script s) (f.script t) 1 (Q.whole (f.poly a)) := by
  intro _ _ _ _ _ _ u v w
  obtain ⟨d,_,hu,rfl,rfl⟩ := f.mem_script.mp u
  obtain ⟨e,_,hv,rfl,rfl⟩ := f.mem_script.mp v
  obtain ⟨rfl,rfl⟩ := mem_whole.mp w
  have g := h hu hv (mem_whole.mpr ⟨rfl,rfl⟩)
  rw [one_smul] at g ⊢
  rw [← map_add,← map_sub]
  refine .mono ?_ (f.zeroOn g)
  intro t k
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl
  · exact ⟨_,by simp,.refl (f.depth d)⟩
  · exact ⟨_,by simp,.refl (f.depth e)⟩
  · exact ⟨_,by simp,f.top⟩

end Desk

namespace Wall.Ordnance

open Lab _root_.Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}

variable {q : Counter S σ}

/-- The whole meter response is one global vertical correction
(whenever the meter has ordinary symbol semantics). -/
def Offset (D : q.desk.Poly) (r : Meter q → ℂ) :=
  D ∈ q.desk.vertical ∧ ∀ (M : Meter q) (L), M.Symbols L → r M = L D

variable {X : A.Rig} {Y : B.Rig} {x : b.shelf.Active X} {y : d.shelf.Active Y}

lemma Offset.ship {D r} (h : Offset D r) (w : Freighter f x y) :
    Offset (w.hom.poly D) (w.paidMore r) := by
  refine ⟨w.hom.vertical h.1,fun M L k => ?_⟩
  exact h.2 (w.meter M) (L ∘ₗ w.hom.poly.toLinearMap) (fun _ _ _ hs ht g =>
    k (hs.pass w.pass) (ht.pass w.pass) (w.hom.correct g))

open ChartBook

lemma Offset.check_out {u D} (h : Offset D (record x u)) (w : Paper (b.q X)) :
    checkOut x w u = Euler.diff D w.χ := by
  refine MvPolynomial.ext _ _ fun m => ?_
  let L : (b.q X).desk.Poly →ₗ[ℂ] ℂ := MvPolynomial.lcoeff ℂ m
  change L _ = L _
  rw [checked]
  exact h.2 _ _ (w.plays L)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
