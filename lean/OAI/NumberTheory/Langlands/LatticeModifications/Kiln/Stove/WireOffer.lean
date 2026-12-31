module

public import OAI.NumberTheory.Langlands.LatticeModifications.WireRight
public import OAI.NumberTheory.Langlands.LatticeModifications.Views
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press.PlateOffer
import OAI.NumberTheory.Langlands.LatticeModifications.ViewPile
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star

/-!
# Battery offers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} (M : s.Press)

/-- A realization of an actor battery. -/
structure Lamp (E : s.N) where
  v : ∀ k, (s.A k).N
  plate : M.Plate E v
  a : s.G.rank E = 1
  b k : (s.c k).rank (v k) = 1

lemma lamp {S : Shelf} (hb : s.Burns S) {E : s.N} (he : s.G.rank E = 1) :
    Nonempty (Lamp M E) := by
  obtain ⟨V,⟨p⟩,hv⟩ := M.plate hb.onGear he
  exact ⟨⟨V,p,he,hv⟩⟩

def baseLamp {Z : s.K} (ha : s.G.rank (s.F Z) = 1) (hb : ∀ k, (s.c k).rank (s.J k Z) = 1) :
    Lamp M (s.F Z) :=
  ⟨_,M.basePlate Z,ha,hb⟩

namespace Wire

variable {M}

structure TracksTwo (X Y Z : s.Wire) (f : Mor (X.v ⊗ₒ Y.v) Z.v)
    (g : Mor (X.a ⊗ₒ Y.a) Z.a) (h : ∀ k, Mor (X.b k ⊗ₒ Y.b k) (Z.b k)) : Prop where
  a : ((s.F.mul ..).hom ≫ₐ s.F.map f) ≫ₐ Z.p = X.p ⊗ₐ Y.p ≫ₐ g
  b : ∀ᶠ k in s.V.f, (((s.J k).mul ..).hom ≫ₐ (s.J k).map f) ≫ₐ Z.q k =
    X.q k ⊗ₐ Y.q k ≫ₐ h k

variable {X Y Z : s.Wire} {E : s.N}

abbrev Flashes (X : s.Wire) (L : Lamp M E) := ∀ k, (s.c k).Cut (X.b k ⊗ₒ L.v k)

def Shines (X : s.Wire) (L : Lamp M E) (A : s.G.Cut (X.a ⊗ₒ E)) (B : X.Flashes L) :
    Prop :=
  s.D.sal A ∧ ∃ t, L.plate.View X.v (s.G.comap (X.p ▷ₐ E) A) t ∧
    ∀ᶠ k in s.V.f, (s.c k).map (X.q k ▷ₐ L.v k) (t k) = B k

lemma shines (L : Lamp M E) {A} (h : s.D.sal A) : ∃ B, X.Shines L A B := by
  obtain ⟨t,v⟩ := L.plate.views X.v (s.G.comap (X.p ▷ₐ E) A)
  exact ⟨_,h,t,v,.of_forall fun _ => rfl⟩

lemma Full.shines (hx : X.Full) (L : Lamp M E) : X.Shines L ⊤ (fun _ => ⊤) := by
  have q : s.G.comap (X.p ▷ₐ E) ⊤ = ⊤ := top_unique ((s.G.map_le _).mp le_top)
  exact ⟨s.D.top _,_,by rw [q]; exact L.plate.view_top _, hx.b.mono fun _ h => h.wr _⟩

lemma Shines.shortfall {L : Lamp M E} {A B} (h : X.Shines L A B) (hx : X.Full) :
    Under s.V (fun _ => 0)
      (fun k => (s.c k).shortfall (B k)) (fun _ => s.G.shortfall A) := by
  obtain ⟨sal,t,v,eq⟩ := h
  have lim : Tendsto (fun k => (s.c k).shortfall (t k)) s.V.f (𝓝 (s.G.shortfall A)) := by
    rw [← (hx.a.wr E).shortfall_comap A]
    simp only [Palet.shortfall, sub_div]
    exact ((L.plate.view_top X.v).size (s.D.top _)).sub (v.size (s.D.comap _ sal))
  apply (Under.of_limit lim le_rfl).via
  filter_upwards [eq,hx.b] with k eq hk
  rw [← eq]
  exact sub_le_sub (sub_le_sub ((hk.wr _).shortfall_map _) le_rfl) le_rfl

lemma Runs.shines {Z : s.K} {A B} (h : (X.wr Z).Runs M A B)
    (ha : s.G.rank (s.F Z) = 1) (hb : ∀ k, (s.c k).rank (s.J k Z) = 1) :
    X.Shines (baseLamp M ha hb) A B := by
  obtain ⟨sal,t,v,eq⟩ := h
  refine ⟨sal, fun k => (s.c k).map ((s.J k).mul X.v Z).inv (t k),
    M.basePlate_view (s.D.comap _ sal) ?_, eq.mono fun k hk => ?_⟩
  · erw [← Palet.comap_inv_seq]
    convert! v using 1
    funext k
    erw [← Palet.map_seq, IsoA.inv_hom, Palet.map_aid]
  · erw [← Palet.map_seq]
    exact hk

variable [Mirror.MirrorKit] [SemiRotorKit.{0,0}]
variable {f : Mor (X.v ⊗ₒ Y.v) Z.v} {g : Mor (X.a ⊗ₒ Y.a) Z.a}
  {h : ∀ k, Mor (X.b k ⊗ₒ Y.b k) (Z.b k)}
variable {L : Lamp M E}

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
lemma TracksTwo.offer (hb : s.Burns S) (sq : X.TracksTwo Y Z f g h)
    (hx : X.Full) (hy : Y.Full) (out : Z.Shows M e) {A B} (shine : Y.Shines L A B) :
    Under s.V e (fun k => (s.c k).offer (L.v k) (B k) (h k) ⊥ / (s.c k).W)
      (fun _ => s.G.offer E A g ⊥ / s.G.W) := by
  obtain ⟨sal,a,v₁,h₁⟩ := shine
  obtain ⟨s₂,b,v₂,h₂⟩ := out.cut
  obtain ⟨r,le,lim⟩ := v₁.offer v₂ (s.D.comap _ sal) (s.D.comap _ s₂)
    L.a L.b hb.depot hb.onGear f
  have q := s.G.offer_quotient E (s.G.comap (Y.p ▷ₐ E) A) _ sq.a ⊥
  rw [(hy.a.wr E).image] at q
  apply (Under.of_limit lim (le.trans (div_le_div_of_nonneg_right q s.G.pos.le))).via
  filter_upwards [h₁,h₂,sq.b,hx.b] with k eq d sq' sur
  have ok := hb.onGear k
  have t := ok.toReady.offer_quotient (ok.floats (L.b k)) (a k) sur sq' ⊥
  erw [← eq, ← t, sub_zero, sub_right_comm, sub_le_sub_iff_right, sub_le_comm]
  rw [← sub_div]
  apply le_trans _ d
  apply div_le_div_of_nonneg_right _ (s.c k).pos.le
  rw [(s.c k).gap_join, sub_le_iff_le_add']
  exact (s.c k).offer_loss ..

set_option autoImplicit true in
set_option backward.isDefEq.respectTransparency.types false in
lemma TracksTwo.waste (hb : s.Burns S) (sq : X.TracksTwo Y Z f g h)
    (hx : X.Full) (hy : Y.Full) (input : X.Shows M d) (out : Z.Shows M e)
    {A B} (shine : Y.Shines L A B) :
    Under s.V (fun k => d k + e k) (fun _ => s.G.waste g A)
      (fun k => (s.c k).waste (h k) (B k)) :=
  (input.rank hx).2.sub (sq.offer hb hx hy out shine)

end Wire

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
