module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill.MarkerBook

/-!
# Rectangular descent

A rectangular interaction between unary books, descended to degree one.
Interpolation of arbitrary grids passes to lower degrees by prescribing
zeros in one coordinate; diagonal membership descends by saturation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill

open ED ED.Torsion ED.Code Filter

variable {R : Type} [Ring R] [Algebra K0 R]

/-- Rectangular interaction in a pair of degrees. -/
def Rect (A B D : Book R) (d e : ℤ) : Prop :=
  ∀ (u v : P) (n : Net d) (m : Net e) (x : n.ι → m.ι → R),
    ∃ f : P → P → R, (∀ t, (f · t) ∈ A d u) ∧ (∀ s, f s ∈ B e v) ∧
      ((fun s => f s s) ∈ D (d+e) (u+v)) ∧
      ∀ i j, f (n.t i) (m.t j) = x i j

variable {A B D : Book R} {d e : ℤ} {u v : P}

lemma Rect.swap (h : Rect A B D d e) : Rect B A D e d := by
  intro v u m n x
  obtain ⟨f, hr, hc, hd, he⟩ := h u v n m (Function.swap x)
  rw [add_comm e, add_comm v]
  exact ⟨Function.swap f, hc, hr, hd, fun _ _ => he _ _⟩

lemma Rect.complete (h : Rect A B D d e) (ha : Fits d (A d u)) (hb : Fits e (B e v))
    (n : Net d) (m : Net e) {f : P → P → R}
    (hr : ∀ t, (f · t) ∈ A d u) (hc : ∀ i, f (n.t i) ∈ B e v) :
    (∀ s, f s ∈ B e v) ∧ (fun s => f s s) ∈ D (d+e) (u+v) := by
  obtain ⟨g, gr, gc, gd, he⟩ := h u v n m (fun i j => f (n.t i) (m.t j))
  have ec i := hb.uniq m (gc _) (hc i) (he i)
  have : g = f := funext fun s => funext fun t =>
    congrFun (ha.uniq n (gr t) (hr t) (fun i => congrFun (ec i) t)) s
  subst g
  exact ⟨gc, gd⟩

variable [Division] [TorsionData] [Phases]

lemma Rect.step [TorsionLaws] (h : Rect A B D (d+1) e)
    (ha : Complete A) (hb : Complete B) (hdg : Detect D)
    (hd : 0 < d) (he : 0 < e) :
    Rect A B D d e := by
  intro u v n m x
  choose c hc hv using fun i => ((hb he).fits v).interp m (x i)
  choose r hr hr' using fun t => ((ha hd).fits u).interp n (fun i => c i t)
  let f s t := r t s
  let g a s t := thetaFn (s-a) • f s t
  have gr a t : (g a · t) ∈ A (d+1) (u-a) :=
    (ha hd).put_mem (hr t) a
  have ext a (n' : Net (d+1)) := h.complete ((ha (by omega)).fits (u-a))
    ((hb he).fits v) n' m (gr a)
  have col (s) : f s ∈ B e v := by
    obtain ⟨a, hf, ht⟩ := (n.fresh_gen.and (theta_gen s)).exists
    have gc (i) : g a ((n.cons hf).t i) ∈ B e v := by
      rcases i with _|i
      · change thetaFn (a-a) • f a ∈ _
        rw [theta_self, zero_smul]
        exact (B _ _).zero_mem
      · have : f (n.t i) = c i := funext fun t => hr' t i
        exact (B _ _).smul_mem _ (this.symm ▸ hc i)
    have hs : thetaFn (s-a) • f s ∈ B e v := (ext a _ gc).1 s
    simpa [inv_smul_smul₀ ht] using (B _ _).smul_mem (thetaFn (s-a))⁻¹ hs
  refine ⟨f, hr, col, ?_, fun i j => (hr' _ i).trans (hv i j)⟩
  apply hdg (by omega)
  intro a
  obtain ⟨n'⟩ := net_exists (show 0 < d+1 by omega)
  rw [add_right_comm, add_sub_right_comm]
  exact (ext a n' (fun _ => (B _ _).smul_mem _ (col _))).2

lemma Rect.low [TorsionLaws] (h : Rect A B D d e)
    (ha : Complete A) (hb : Complete B) (hdg : Detect D)
    (hd : 0 < d) (he : 0 < e) :
    Rect A B D 1 1 := by
  have h' : Rect A B D 1 e := descend (fun x => Rect A B D x e) h
    (fun _ hx _ ih => ih.step ha hb hdg hx he) zero_lt_one (by omega)
  exact (descend (fun x => Rect B A D x 1) h'.swap
    (fun _ hx _ ih => ih.step hb ha hdg hx zero_lt_one) zero_lt_one (by omega)).swap

/-- Initial rectangular hypothesis at zero twists. -/
def SurfaceAt (A B : Words R) (D : P → Words R) (d e : ℤ) : Prop :=
  ∀ (n : Net d) (m : Net e) (x : n.ι → m.ι → R),
    ∃ f : P → P → R, (∀ t, (f · t) ∈ A) ∧ (∀ s, f s ∈ B) ∧
      (∀ a b, (fun s => f (s+a) (s+b)) ∈ D (d*a+e*b)) ∧
      ∀ i j, f (n.t i) (m.t j) = x i j

def Net.shift (n : Net d) (a : P) : Net d where
  ι := n.ι
  t i := n.t i + a
  inj _ _ h := n.inj (by simpa using h)
  card := n.card

lemma SurfaceAt.rect (h : SurfaceAt (A d 0) (B e 0) (D (d+e)) d e)
    (ha : Chapter A d) (hb : Chapter B e) (hd : 0 < d) (he : 0 < e) :
    Rect A B D d e := by
  intro u v n m x
  obtain ⟨a,rfl⟩ : ∃ a, u = d*a := ⟨_, (mul_div_cancel₀ _ (by exact_mod_cast hd.ne')).symm⟩
  obtain ⟨b,rfl⟩ : ∃ b, v = e*b := ⟨_, (mul_div_cancel₀ _ (by exact_mod_cast he.ne')).symm⟩
  obtain ⟨f, hr, hc, ht, hg⟩ := h (n.shift a) (m.shift b) x
  refine ⟨fun s t => f (s+a) (t+b), fun t => ?_, fun s => ?_, ht a b, hg⟩
  · simpa using ha.shift (hr (t+b)) a
  · simpa using hb.shift (hc (s+a)) b

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill
