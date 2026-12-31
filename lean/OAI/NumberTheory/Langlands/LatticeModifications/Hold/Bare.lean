module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Tray

/-!
# Direct Ector fulfillment and budget
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory

open Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}

variable [Serre.Available.{0}]
variable {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}}
variable (c : Rider x U m Y) (r : Sun C D ι E L) (z : AF c.G L)
variable [Abel E] [Measured E] [Abel L] [Measured L]

variable {c r z}

omit [Serre.Available] [Abel E] [Measured E] in
lemma lit {s : Sky ι D E} {X} (h : s.Bright X) : s.Lit 0 X := by
  obtain ⟨a, ha, l⟩ := h
  have h0 : a ≤ 0 := fun i => (ha i).le
  exact fun _ hu => l (h0.trans hu)

omit [Serre.Available] in
lemma iso_seen {s : Sky ι D E} {F : C ⥤ D} (path : s.Path F)
    {A B} (a : s.Bright (F.obj A)) (b : s.Bright (F.obj B))
    {f : A ⟶ B} (see : ∀ x, 0 ≤ x → (s.map x (F.map f)).IsIso) : IsIso f := by
  obtain ⟨g, h⟩ := path.factor (𝟙 B) f b (lit a) (lit b)
    (fun x hx => (see x hx).monic) (by rw [(see _ le_rfl).epic.range]; exact le_top)
  refine ⟨g, ?_, h⟩
  apply path.faithful a (lit a)
  apply (see _ le_rfl).monic.cancel.mp
  unfold Sky.map
  rw [← AF.onTri_comp, ← AF.onTri_comp, ← F.map_comp, ← F.map_comp]
  rw [Category.assoc, h, Category.id_comp, Category.comp_id]

def Lens.restrict {P Q : c.V → Prop} (t : Lens c r z P) (h : ∀ v, Q v → P v) :
    Lens c r z Q where
  bib p := t.bib (h _ p)
  bright p := t.bright (h _ p)
  ride p q := t.ride (h _ p) (h _ q)

omit [Measured E] in
lemma Lens.ector (t : Lens c r z c.Here)
    (iso : ∀ v (p : c.Here v), (t.bib p).inc.IsIso)
    {v} (p : c.Here v) {A} (f : A ⟶ (t.bib p).obj)
    (h : ∀ u, 0 ≤ u → (r.s.map u (r.F.map f)).Monic)
    (exact : r.e.Exact) :
    Ector c r z (r.map f ≫ₐ (t.bib p).inc) where
  monic := (exact.map_monic (h _ le_rfl)).seq (t.bib p).monic
  nearly _ _ q ε hε := by
    refine ⟨t.restrict (fun _ r => r.1), ⟨f, h, rfl⟩, ?_⟩
    exact le_trans ((len L).iso (iso _ q).iso).ge
      (le_add_of_nonneg_right hε.le)

lemma Post.Pays.tray_relates {P : Post c} (p : P.Pays)
    {Z : Type} {k : Recipe U c.p Z} {wide : Qty → Prop} {vol fee Ω}
    (g : (tray k wide vol fee Ω).GoodAt P.st P.width) (w : Worthy P.st c.p vol)
    {n l : ℝ} (e : r.e.Scales n) (pos : 0 < n) (scale : z.Scales l)
    (path : r.s.Path r.F)
    {A : C} {T : D} {q : r.F.obj A ⟶ T}
    (src : r.s.Lit 0 (r.F.obj A)) (tgt : r.s.Lit 0 T)
    {i : Mor (r.read A) (z (c.val P.seat))}
    (ector : Ector c r z i)
    (covers : z.sub (k.k P.width P.a Ω) ≤ (i ≫ₐ z.map P.route).push (r.e.sub (r.s.map 0 q).ker)) :
    r.s.Relates r.F q (l / n * (P.mass * fee P.width Ω)) := by
  apply p.relates g e pos scale path src tgt ector covers
  obtain ⟨y, s⟩ := p.swell
  rw [← mul_add, ← mul_add]
  change _ ≤ _ * (_ * (fee _ _ + (vol _ - fee _ _)))
  rw [add_sub_cancel, ← w.price s, div_mul_eq_mul_div, le_div_iff₀ pos, mul_comm _ n]
  change _ ≤ l * len c.G P.val
  rw [← scale.len_mul, ← e.len_mul]
  exact (len L).monic_le (ector.monic.seq (scale.exact.map_monic p.route.monic))

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
