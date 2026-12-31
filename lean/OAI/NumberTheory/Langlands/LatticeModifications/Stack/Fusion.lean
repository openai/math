module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Wide
import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Absorb

/-!
# Fusing albums under a speed change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open CategoryTheory.Langlands

open Anchor Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}

omit [GenericKit] in
private lemma box {n Z} {P : Profile n Z} {p : ℝ} (hp : 0 ≤ p) {v w : P.Panel → ℝ}
    {s t : ℝ} (le : s ≤ t) (h : ∀ i, v i * s ≤ w i * t) (i) :
    P.boxWeight p v i * s ≤ P.boxWeight p w i * t := by
  rcases i with i | i
  · induction i using Fin.cases with
    | succ j => exact h _
    | zero =>
      rw [Profile.boxWeight_zero, Profile.boxWeight_zero]
      generalize Fin.last _ = i
      induction i using Fin.cases with
      | zero => simpa
      | succ j =>
        simp only [Fin.cases_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h _) hp
  · exact h _

omit [GenericKit] in
private lemma contact {q : l.Quake} {v w : Speeds S} {s t : ℝ} (le : s ≤ t)
    (h : ∀ i, v i * s ≤ w i * t) {x y} (c : q.Contact w t x y) : q.Contact v s x y :=
  Tags.String.Box.mono c Tags.depth_antitone (box (by positivity) le (fun _ => h _))

variable {v w : Speeds S} {u : ℝ}

omit [GenericKit] in
lemma ticket_mono {a} {b : Banner l a} {e : Episode I l a} {J} {Ω : Plaque S} {t}
    (ht : 0 ≤ t) (le : b.w ≤ v) :
    ticket (atSpeed b v J) e e.r Ω t ≤ ticket b e e.r Ω t := by
  rintro n s ⟨quay, hr, hs, g, mem, g', eq, c⟩
  exact ⟨quay, hr, hs, g, mem, g', eq,
    contact le_rfl (fun i => mul_le_mul_of_nonneg_right (le i) ht) c⟩

lemma packed_mono {r : Station I l y} {A : Badges} {μ : E → f.Single}
    {t} {K L : (pages r A μ).Pages}
    (p : (pages r A μ).Packed U t K) (h : K ≤ L) :
    (pages r A μ).Packed U t L :=
  fun n ε he => (p n ε he).mono fun i ok e x hx =>
    (gap_anti_right (h i e) _).trans (ok e x hx)

namespace Album

variable {r : Station I l y} {A : Badges} {μ : E → f.Single} {k : ℕ}

def slow (w : Speeds S) (x : Fleck r.v k) :=
  { x with blot := {x.blot with w := w} }

def fuse (w : Speeds S) (u : ℝ) (L D : Album r A μ k) : Album r A μ k where
  book := L.book ⊔ D.book
  jet x q := L.jet (slow w x) (q/u) ⊔ D.jet x q
  le _ _ _ _ := sup_le_sup (L.le ..) (D.le ..)

omit [GenericKit] in
private lemma shrink (hu : 1 ≤ u) (x : Fleck r.v k) (le : x.blot.w ≤ u • w)
    {q : ℝ} (hq : 0 < q) {m} :
    flit (U := U) r A (slow w x) (q/u) m ≤ flit r A x q m := by
  rintro g n ⟨i, s⟩ ⟨⟨leg, y, near, c, tr⟩, inside⟩
  refine ⟨⟨leg, y, near, contact ?_ ?_ c, tr⟩, inside⟩
  · simpa using mul_le_mul_of_nonneg_left ((one_div q).ge.trans
      ((div_le_div_of_nonneg_right hu hq.le).trans (inv_div q u).ge)) (g.pos i).le
  · intro j
    change x.blot.w j * (g.w i * q⁻¹) ≤ w j * (g.w i * (q/u)⁻¹)
    have gi := g.pos i
    refine (mul_le_mul_of_nonneg_right (le j) (by positivity)).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, inv_div]
    exact le_of_eq (by ring)

lemma Keeps.fuse {L D : Album r A μ k} {t cost x j J}
    (h : L.Keeps U t cost x w j) (g : D.Keeps U t cost x v J)
    (hu : 1 ≤ u) (eq : u * j = J) (le : v ≤ u • w) :
    (L.fuse w u D).Keeps U t cost x v J where
  ordinary := h.ordinary.absorb g.ordinary le_rfl
  wins := h.wins
  packed := packed_mono g.packed le_sup_right
  mark a lit e q hq m hm := by
    have up := zero_lt_one.trans_le hu
    have hq' : q/u ∈ Set.Ioo 0 j :=
      ⟨div_pos hq.1 up, (div_lt_iff₀' up).mpr (hq.2.trans_eq eq.symm)⟩
    exact (h.mark (slow w a) ⟨lit.reads,lit.near⟩ rfl _ hq' m hm).absorb
      (g.mark a lit e q hq m hm) (shrink hu a (e.le.trans le) hq.1)
  moored := g.moored

end Album

variable {a : S.QuakeShape} {b : Banner l a} {μ : E → f.Single} {J : ℝ}

section
variable {r : Station I l (fun _ => a)} {X Y A : Badges}

private lemma rect_mono (lace : Laced r μ)
    {h : CatWords X Y A} (i : I) (x : E) {y y' z z'}
    (hy : y ≤ y') (hz : z ≤ z') :
    r.rect (μ x).D ⊤ h i y z ≤ r.rect (μ x).D ⊤ h i y' z' := by
  obtain ⟨w,hw⟩ := lace _ _ _ h x i
  rw [← hw, ← hw]
  exact (IsoA.sub _).monotone (Sb.tensor_mono hy hz)

def fuse (u : ℝ) (L : Duet b r X Y μ) (D : Duet (atSpeed b v J) r X Y μ) :
    Duet (atSpeed b v J) r X Y μ :=
  ⟨L.left.fuse b.w u D.left, L.right.fuse b.w u D.right⟩

private lemma jet_le {k} (L D : Album r A μ k) (hu : 0 < u) {q : ℝ} {x} (i e) :
    L.jet (Album.slow w x) q i e ≤ (L.fuse w u D).jet x (u*q) i e := by
  change _ ≤ L.jet (Album.slow w x) (u*q/u) i e ⊔ D.jet x (u*q) i e
  rw [mul_div_cancel_left₀ _ hu.ne']
  exact le_sup_left

lemma fuse_bill (hu : 0 < u)
    (L : Duet b r X Y μ) (D : Duet (atSpeed b v J) r X Y μ)
    (p : Partition b.x b.z X Y A) (lace : Laced r μ)
    {ι : Type} [Fintype ι] (list : ι → b.Plaint r.v) (i x)
    {W} (hw : 0 < W) :
    L.bill list A i W x ≤ (fuse u L D).bill (inflate v J u ∘ list) A i W x := by
  rw [L.bill_eq list p lace (fun _ => x) i,
    (fuse u L D).bill_eq _ p lace (fun _ => x) i]
  refine div_le_div_of_nonneg_right (rk_mono (Finset.sup_mono_fun ?_))
    (mul_pos ((pages _ _ _).unit_pos i) hw).le
  intro j _
  refine genRed_mono _ (rect_mono lace i x ?_ ?_)
  · exact jet_le L.left D.left hu i x
      (w := b.w) (q := (list j).q.1) (x := (atSpeed b v J).left (list j).port (list j).c)
  · exact jet_le L.right D.right hu i x
      (w := b.w) (q := (list j).q.2) (x := (atSpeed b v J).right (list j).port (list j).c)

end

lemma Displays.fusion {e : Episode I l a} {p : Partition b.x b.z e.X e.Y e.A}
    {L : Duet b e.r e.X e.Y μ} {D : Duet (atSpeed b v J) e.r e.X e.Y μ} {Ω t}
    (h : Displays (e := e) p L Ω t)
    (g : Displays (e := e) (b := atSpeed b v J) p D Ω t)
    (hu : 1 ≤ u) (eq : u * b.j = J) (le : v ≤ u • b.w) :
    Displays (e := e) (b := atSpeed b v J) p (fuse u L D) Ω t := by
  have mono : D.product p ≤ (fuse u L D).product p :=
    fun i x => rect_mono h.laced i x le_sup_right le_sup_right
  exact ⟨h.left.fuse g.left hu eq le, h.right.fuse g.right hu eq le,
    packed_mono g.product_packed mono, h.laced, g.product_covers.mono mono⟩

omit [GenericKit] in
lemma inflate_good (hu : 0 < u) (eq : u * b.j = J) {V} {d : b.Plaint V} {Ω}
    (h : d.Good U Ω) : (inflate v J u d).Good U Ω := by
  refine ⟨⟨h.reads, ?_, h.nears⟩, h.inside⟩
  refine ⟨mul_pos hu h.fits.1, mul_pos hu h.fits.2.1, ?_⟩
  change u * d.q.1 + u * d.q.2 < J
  rw [← eq, ← mul_add, mul_lt_mul_iff_right₀ hu]
  exact h.fits.2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
