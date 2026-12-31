module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Ore
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot.Beacon

/-! # Requesting an invoice -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

section
variable [C.Flourishes]

def Ask (m : Prop) (z : i.Q.Pixel) (x : (i.spot z).K) :=
  Later i (fun _ (f : C.Road _ _) => Invoice m _ (f.send z x))

variable {m : Prop} {z t d : i.Q.Pixel} {x : (i.spot z).K}

lemma Invoice.ask [Finite σ] (h : Invoice m z x) : Ask m z x :=
  .always fun _ => h.pull

namespace Ask

lemma some (h : Ask m z x) :
    ∃ j, ∃ f : C.Road i j, Invoice m _ (f.send z x) := Later.some h

lemma pull (h : Ask m z x) (f : C.Road i j) :
    Ask m _ (f.send z x) :=
  (Later.move h f).mono fun _ g => (f.send_follow g (Invoice m) z x).mp

lemma after (f : C.Road i j) (h : Ask m _ (f.send z x)) : Ask m z x :=
  Flourishes.ore.later f (Later.mono h fun _ g => (f.send_follow g (Invoice m) z x).mpr)

lemma cover (p : Pairing z t d)
    (a : Ask m _ (zoomK p.left x)) (b : Ask m _ (zoomK p.right x)) :
    Ask m z x := by
  refine (Later.and a b).mono ?_
  rintro _ (f : C.Road _ _) ⟨a,b⟩
  refine .cover (p.pull f) ?_ ?_
  · rw [f.zoom_send p.left]; exact a
  · rw [f.zoom_send p.right]; exact b

variable [Finite σ]

lemma void (h : z.set = ∅) : Ask m z x :=
  (Invoice.void h).ask

lemma pay (p : Pairing z t d)
    (a : Chip (purse m i d) t (zoomK p.left x)) (b : Ask m _ (zoomK p.right x)) :
    Ask m z x := by
  refine Later.mono b ?_
  intro _ (f : C.Road _ _) c
  refine .pay (p.pull f) ?_ ?_
  · rw [f.zoom_send p.left]; exact a.pull (f.purse_pays le_rfl) le_rfl
  · rw [f.zoom_send p.right]; exact c

end Ask
end

namespace Ask
variable [Finite σ] [C.Wealthy]
lemma patch {w : Plot i} (e : w.d ≤ w.z) {x} (h : w.Hit x)
    (a : Ask w.meter _ (zoomK e x)) : Ask w.meter _ x := by
  obtain ⟨p,r⟩ := h
  have l : p.D ≤ p.Z := Set.preimage_mono e
  have q : Pairing p.Z p.Y p.D :=
    pairing (by simpa only [inf_eq_right.mpr l] using
      (C.battalion.floor p.atSite).strip_cover p.Z p.D)
  refine after p.f (pay q ?_ ?_)
  · rw [← p.f.focus_as]; exact r
  · rw [p.f.zoom_send e]; exact a.pull p.f

end Ask

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
