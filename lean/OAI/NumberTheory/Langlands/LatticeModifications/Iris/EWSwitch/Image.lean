module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WP
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Amplified display in the fog category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch

open PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} (s : Station I) {p : Lamps M}
variable (h : Holders p) {X Y : Battery M}

def CleanYears (s : Station I) (h : Holders p) : Prop :=
  ∀ᶠ i in s.U.f,
    (p i).Good ∧ (h i).Valid ∧
    (∀ (X : M.N i) (A : (h i).c.Cut X), (h i).sal A) ∧
    (h i).alpha (h i).width = (p i).τ

abbrev raw (A : h.Cuts X) : Draw p X :=
  fun i => (h i).showCut (A i)

variable [Serre.Available.{0}]

abbrev image (D : Battery M) (A : h.Cuts X) : Sb (dst s p (combine X D)) :=
  view s (trail (raw h A) D)

abbrev Ship (p : Lamps M) (X D Y E : Battery M) :=
  IsoA (dst s p (combine X D)) (dst s p (combine Y E))

def Same {s : Station I} {D E : Battery M} (e : Ship s p X D Y E)
    (A : h.Cuts X) (B : h.Cuts Y) : Prop :=
  e.hom.push (image s h D A) = image s h E B

variable {s h}
variable {D E : Battery M} {e : Ship s p X D Y E}
  {A A' : h.Cuts X} {B B' : h.Cuts Y}

theorem image_inf (hc : CleanYears s h) :
    image s h D (A ⊓ A') = image s h D A ⊓ image s h D A' := by
  refine Eq.trans ?_ ((air s p).fuse.cut_inf ..)
  apply (air s p).cut_congr
  filter_upwards [hc] with i ⟨g,v,sal,_⟩
  dsimp only [trail, raw, Pi.inf_apply]
  rw [v.inf (sal ..) (sal ..), g.bright.wr_inf]

theorem Same.inf (h1 : Same h e A B) (hc : CleanYears s h) (h2 : Same h e A' B') :
    Same h e (A ⊓ A') (B ⊓ B') := by
  unfold Same at *
  rw [image_inf hc, image_inf hc, e.hom_monic.push_inf, h1, h2]

theorem image_sup (hc : CleanYears s h) :
    image s h D (A ⊔ A') = image s h D A ⊔ image s h D A' := by
  refine Eq.trans ?_ ((air s p).fuse.cut_sup ..)
  apply (air s p).cut_congr
  filter_upwards [hc] with i ⟨g,v,sal,_⟩
  dsimp only [trail, raw, Pi.sup_apply]
  rw [v.sup (sal ..) (sal ..), g.bright.wr_sup]

theorem Same.sup (h1 : Same h e A B) (hc : CleanYears s h) (h2 : Same h e A' B') :
    Same h e (A ⊔ A') (B ⊔ B') := by
  unfold Same at *
  rw [image_sup hc, image_sup hc, Mor.push_sup, h1, h2]

abbrev scalar (s : Station I) (h : Holders p) (t : I → ℝ) : Scalar (air s p).world :=
  (air s p).descAT fun i => (h i).alpha (t i)

theorem image_push (hc : CleanYears s h) (t : I → ℝ) :
    image s h D (fun i => (tau (t i) _).push (A i)) =
      ((scalar s h t).app _).push (image s h D A) := by
  refine Eq.trans ?_ ((air s p).fuse.cut_push
    (fun i => ((h i).alpha (t i)).app _) (trail (raw h A) D))
  apply (air s p).cut_congr
  filter_upwards [hc] with i ⟨g,v,sal,_⟩
  dsimp only [trail, raw, combine]
  rw [v.push _ (sal ..), g.bright.wr_push]
  congr 1
  exact (v.compat _ _ _).symm

theorem Same.push (h1 : Same h e A B) (hc : CleanYears s h) (t : I → ℝ) :
    Same h e (fun i => (tau (t i) _).push (A i))
      (fun i => (tau (t i) _).push (B i)) := by
  unfold Same at *
  rw [image_push hc, image_push hc, ← h1,
    ← Mor.seq_push, ← Mor.seq_push]
  congr 1
  exact ((scalar s h t).natural _).symm

theorem image_pull (hc : CleanYears s h) (t : I → ℝ) :
    image s h D (fun i => (tau (t i) _).pull (A i)) =
      ((scalar s h t).app _).pull (image s h D A) := by
  refine Eq.trans ?_ ((air s p).fuse.cut_pull
    (fun i => ((h i).alpha (t i)).app _) (trail (raw h A) D))
  apply (air s p).cut_congr
  filter_upwards [hc] with i ⟨g,v,sal,_⟩
  dsimp only [trail, raw, combine]
  rw [v.pull _ (sal ..), g.bright.wr_pull]
  congr 1
  exact (v.compat _ _ _).symm

theorem Same.pull (h1 : Same h e A B) (hc : CleanYears s h) (t : I → ℝ) :
    Same h e (fun i => (tau (t i) _).pull (A i))
      (fun i => (tau (t i) _).pull (B i)) := by
  unfold Same at *
  rw [image_pull hc, image_pull hc, ← h1, e.push_eq_pull, e.push_eq_pull,
    ← Mor.seq_pull, ← Mor.seq_pull]
  congr 1
  exact (scalar s h t).natural _

section

variable {N : Ac.{0}} [Tensor N]

private def turn (x y d v : N) :
    Mor ((x ⊗ₒ y) ⊗ₒ (d ⊗ₒ v)) ((y ⊗ₒ d) ⊗ₒ (x ⊗ₒ v)) :=
  (tAssoc ..).inv ≫ₐ
    ((tAssoc ..).hom ≫ₐ (tBraid ..).hom) ▷ₐ v ≫ₐ
    (tAssoc ..).hom

omit [Serre.Available.{0}] in
private theorem turn_iso (x y d v : N) : (turn x y d v).IsIso :=
  (tAssoc ..).inv_isIso.seq
    (((tRight v).map_isIso ((tAssoc ..).hom_isIso.seq
      (tBraid ..).hom_isIso)).seq (tAssoc ..).hom_isIso)

end

omit [Serre.Available.{0}] in
private theorem turn_step {b : Bench} {q : Lamp b} {g : Holder q} (hv : g.Valid)
    (sal : ∀ x (C : g.c.Cut x), g.sal C) {x y v l}
    (A : g.c.Cut x) (B : g.c.Cut y) (d)
    (f : Mor l (x ⊗ₒ v)) (hf : g.c.map f ⊤ = g.c.wr A v) :
    (q.eval.map (turn x y d v)).push
        (q.wr (g.showCut (g.g.rect A B)) (d ⊗ₒ v)) =
    (q.eval.map ((y ⊗ₒ d) ◁ₐ f)).push
        (q.wr (q.wr (g.showCut B) d) l) := by
  simp only [← hv.wr _ (sal ..), ← hv.map _ (sal ..)]
  have move : g.c.Moves (g.c.wr (g.g.rect A B) (d ⊗ₒ v)) (turn x y d v)
      (g.g.rect (g.c.wr B d) (g.c.wr A v)) :=
    (g.c.assoc_wr_wr _ d v).inv.seq
      ((((g.g.assoc_wr A B d).seq (g.g.braid ..)).wr v).seq (g.g.assoc_wr ..))
  rw [move.eq]
  change _ = g.showCut (g.c.map _ (g.g.rect (g.c.wr B d) ⊤))
  rw [g.g.map_rect, hf, Palet.map_aid]

abbrev box (h : Holders p) (A : h.Cuts X) (B : h.Cuts Y) :
    h.Cuts (combine X Y) :=
  fun i => (h i).g.rect (A i) (B i)

def Represented (s : Station I) (h : Holders p) (A : h.Cuts X) (V : Battery M) :=
  ∃ L, SmallRank s L ∧ ∃ f : Column L (combine X V),
    ∀ᶠ i in s.U.f, (h i).c.map (f i) ⊤ = (h i).c.wr (A i) (V i)

private theorem turn_box (hc : CleanYears s h)
    (X Y D V : Battery M) :
    ∃ e : Ship s p (combine X Y) (combine D V) (combine Y D) (combine X V),
      ∀ (A : h.Cuts X) (B : h.Cuts Y) {L} (f : Column L (combine X V)),
        (∀ᶠ i in s.U.f, (h i).c.map (f i) ⊤ = (h i).c.wr (A i) (V i)) →
        e.hom.push (image s h (combine D V) (box h A B)) =
          view s (castOn (trail (raw h B) D) f) := by
  let g := air s p
  let k : Edge p (combine (combine X Y) (combine D V))
      (combine (combine Y D) (combine X V)) :=
    fun i => (p i).eval.map (turn ..)
  have ki : (g.fuse.map k).IsIso :=
    g.map_isIso (Eventually.of_forall fun i => (p i).eval.map_isIso (turn_iso ..))
  refine ⟨ki.iso, fun A B L f hf =>
    (g.fuse.cut_push k _).symm.trans (g.cut_congr ?_)⟩
  filter_upwards [hc,hf] with i ⟨_,v,sal,_⟩ hi
  exact turn_step v sal _ _ _ _ hi

theorem Similar.ship_box {κ : Type*} {Z : Battery M}
    {P : κ → h.Cuts Y} {Q : κ → h.Cuts Z}
    (sim : Similar s (fun k => trail (raw h (P k)) D)
      (fun k => trail (raw h (Q k)) E))
    (hc : CleanYears s h) {V} (hv : SmallRank s (combine X V)) :
    ∃ e : Ship s p (combine X Y) (combine D V) (combine X Z) (combine E V),
      ∀ (A : h.Cuts X), Represented s h A V →
        ∀ k, Same h e (box h A (P k)) (box h A (Q k)) := by
  obtain ⟨j,hj⟩ := turn_box hc X Y D V
  obtain ⟨l,hl⟩ := turn_box hc X Z E V
  obtain ⟨d,hd⟩ := sim _ hv
  refine ⟨(j.trans d).trans l.symm, ?_⟩
  rintro A ⟨L,hL,f,hf⟩ k
  change ((_ ≫ₐ _) ≫ₐ l.inv).push _ = _
  rw [Mor.seq_push, Mor.seq_push, hj _ _ f hf, hd _ hL, ← hl _ _ f hf,
    ← Mor.seq_push, l.hom_inv, Mor.aid_push]

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.EWSwitch
