module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site.SpotSub

/-! # Coverage with nested chip payments -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

open Site

/-- Cover `z` by two subpixels. -/
structure Pairing (z t d : i.Q.Pixel) : Prop where
  left : t ≤ z
  right : d ≤ z
  cover : z ≤ t ⊔ d

lemma pairing {z t d : i.Q.Pixel} (e : t ⊔ d = z) : Pairing z t d := by
  subst z
  exact ⟨le_sup_left,le_sup_right,le_rfl⟩

lemma Pairing.pull {z t d : i.Q.Pixel} (h : Pairing z t d) (f : C.Road i j) :
    Pairing (f.pixel z) (f.pixel t) (f.pixel d) :=
  ⟨Set.preimage_mono h.left,Set.preimage_mono h.right,Set.preimage_mono h.cover⟩

abbrev zoomK {z t : i.Q.Pixel} (e : t ≤ z) := (zoom e).kPull

inductive Invoice (m : Prop) : ∀ z : i.Q.Pixel, (i.spot z).K → Prop
  | void {z x} (e : z.set = ∅) : Invoice m z x
  | cover {z t d} (p : Pairing z t d) {x} :
    Invoice m t (zoomK p.left x) → Invoice m d (zoomK p.right x) → Invoice m z x
  | pay {z t d} (p : Pairing z t d) {x} :
    Chip (purse m i d) t (zoomK p.left x) → Invoice m d (zoomK p.right x) → Invoice m z x

variable [C.Flourishes] {k : C.Site} {m : Prop}
  {z t d : i.Q.Pixel} {x : (i.spot z).K}

namespace Road

variable (f : C.Road i j)

abbrev send (z : i.Q.Pixel) := (f.focus (z:=z) le_rfl).kPull

lemma zoom_send (h : t ≤ z) (a : f.pixel t ≤ f.pixel z) (x) :
    zoomK a (f.send z x) = f.send t (zoomK h x) := by
  unfold zoomK send
  rw [← Node.Map.kPull_trans,← Node.Map.kPull_trans]; rfl

lemma focus_as {s} (a : s ≤ f.pixel z) (x) :
    (f.focus a).kPull x = zoomK a (f.send z x) :=
  Node.Map.kPull_trans (zoom a) (f.focus le_rfl) x

end Road

lemma Invoice.pull [Finite σ] (h : Invoice m z x) (f : C.Road i j) :
    Invoice m (f.pixel z) (f.send z x) := by
  induction h with
  | void e => exact .void (by rw [GD.Pixel.set_pull,e]; rfl)
  | cover p _ _ a b =>
    refine .cover (p.pull f) ?_ ?_
    · rw [f.zoom_send p.left]; exact a
    · rw [f.zoom_send p.right]; exact b
  | pay p l _ b =>
    refine .pay (p.pull f) ?_ ?_
    · rw [f.zoom_send p.left]; exact l.pull (f.purse_pays le_rfl) le_rfl
    · rw [f.zoom_send p.right]; exact b

/-- Transport identity, also for other dependent properties. -/
lemma Road.send_as (f : C.Road i j) (P : ∀ s, (j.spot s).K → Prop)
    {s} (e : s = f.pixel z) (x) :
    P _ (f.send z x) ↔ P s ((f.focus e.le).kPull x) := by subst s; rfl

lemma Road.send_id (P : ∀ s, (i.spot s).K → Prop) (z x) :
    P _ (Road.send (.id i) z x) ↔ P z x := by
  rw [Road.send_as _ P (Battalion.Move.id_pixel z).symm]
  change P z ((Node.Map.refl _).kPull x) ↔ _
  rw [Node.Map.kPull_refl]

abbrev Road.follow (f : C.Road i j) (g : C.Road j k) : C.Road i k := g.comp f

lemma Road.send_follow (f : C.Road i j) (g : C.Road j k)
    (P : ∀ s, (k.spot s).K → Prop) (z x) :
    P _ ((f.follow g).send z x) ↔ P _ (g.send _ (f.send z x)) := by
  rw [Road.send_as _ P (g.comp_pixel f z).symm]
  unfold Road.send
  rw [← Node.Map.kPull_trans]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
