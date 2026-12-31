module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Reel.Turbine

/-!
# Zipping the sleeves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Reel.Turbine

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}


variable [Serre.Available.{0}]
variable {v : Reel e m p n} {w : ∀ i, (e i).Power} {E : ∀ i, (b i).N} {r : ℝ}

structure Link (t : Turbine v w E r) (x y : Sleeve e m) where
  step : (x.bolt w E).Cells y
  iso : IsoA (t.home.af x.obj) y.obj
  sends : (x.bolt w E).Sends y step iso.hom
  hom : (x.bolt w E).strip.Visible p y.strip iso.hom
  inv : y.strip.Visible p (x.bolt w E).strip iso.inv

variable {t : Turbine v w E r} {x y x' y' : Sleeve e m}

lemma link (t : Turbine v w E r)
    (f : ∀ i, IsoA ((x.bolt w E).base i).obj (y.base i).obj)
    (h : Sleeve.Couple p (x.bolt w E) y f) :
    ∃ l : t.Link x y, l.step = fun i => (f i).hom := by
  obtain ⟨i,a,b⟩ := h
  exact ⟨⟨_,i,a.sends,a.result,b.result⟩, rfl⟩

variable (l : t.Link x y) (l' : t.Link x' y')

def Link.pass : IsoA (t.away.af (v.read x.strip)) (v.read y.strip) :=
  (t.jump x).trans ⟨v.map _ _ l.iso.hom, v.map _ _ l.iso.inv,
    by erw [← v.map_seq l.hom l.inv,l.iso.hom_inv,v.map_id],
    by erw [← v.map_seq l.inv l.hom,l.iso.inv_hom,v.map_id]⟩


lemma Link.pass_sq {a b f g}
    (hf : x.Reads x' p a f) (hg : y.Reads y' p b g)
    (sq : ∀ i,
      ((w i).T.right (E i)).map (a i) ≫ₐ l'.step i = l.step i ≫ₐ b i) :
    t.away.af.map (v.map x.strip x'.strip f) ≫ₐ l'.pass.hom =
      l.pass.hom ≫ₐ v.map y.strip y'.strip g := by
  change _ ≫ₐ (t.jump x').hom ≫ₐ v.map _ _ l'.iso.hom =
    ((t.jump x).hom ≫ₐ v.map _ _ l.iso.hom) ≫ₐ _
  erw [Mor.seq_assoc, ← Mor.seq_assoc _ (t.jump x').hom, t.jump_map _ _ hf.result,
    Mor.seq_assoc, ← v.map_seq (t.visible _ _ hf.result) l'.hom, ← v.map_seq l.hom hg.result]
  congr 2
  apply (Sq.Square.seq (t.sends x x' hf.sends) l'.sends).unique
  have h := Sq.Square.seq l.sends hg.sends
  unfold Sleeve.total at *
  rw [← ULPlan.map_seq] at h ⊢
  exact (funext sq).symm ▸ h

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Reel.Turbine
