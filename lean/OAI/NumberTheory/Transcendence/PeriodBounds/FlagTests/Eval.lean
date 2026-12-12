module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NegativeTile
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Tight

/-!
# Evaluation of separate factors

To decouple across the axes while producing a tensor with a given
interface (layout of output taps), we use one-sided coupled
certificates (`Eval`). For producing them we exhibit kernels
on supported indices locally (`Echo`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation GHZ PhaseCost Tensor Tensor.Flat Matrix

variable {A X Y : Type} {S T : PortLayout}

/-- Prescription of a kernel on given port states, locally. -/
def Echo (S T : PortLayout) (e : A → S.port) (f : A → T.port → ℂ) : Prop :=
  ∃ K : S.port × T.port → ℂ, (S.bank.prod T.bank).Pure K ∧
    ∀ a v, K (e a,v) = f a v

namespace Echo
variable {e : A → S.port} {f g : A → T.port → ℂ}

lemma const (c : ℂ) : Echo S T e (fun _ _ => c) :=
  ⟨_,Layout.pure_const _ c,fun _ _ => rfl⟩

lemma cong (hf : Echo S T e f) (h : ∀ a v, f a v = g a v) : Echo S T e g :=
  (funext fun a => funext (h a) : f = g) ▸ hf

lemma mul (hf : Echo S T e f) (hg : Echo S T e g) :
    Echo S T e (fun a v => f a v * g a v) := by
  obtain ⟨K,h,i⟩ := hf
  obtain ⟨L,p,q⟩ := hg
  exact ⟨_, h.mul p, fun _ _ => congrArg₂ _ (i ..) (q ..)⟩

lemma spot (t : ℝ)
    (h : ∀ a b v w, S.net.rel t (e a) (e b) → T.net.rel t v w → f a v = f b w) :
    Echo S T e f := by
  let L := S.net.prod T.net
  let p (x : A × T.port) := L.coord t (e x.1, x.2)
  let g (x : A × T.port) := f x.1 x.2
  have r : Function.FactorsThrough g p := fun _ _ hxy => by
    have H := (L.coord_eq_iff ..).mp hxy
    exact h _ _ _ _ H.1 H.2
  refine ⟨fun u => Function.extend p g 0 (L.coord t u),
    Layout.At.pure (s := wall t) (fun _ _ hxy =>
      congrArg _ (L.at_coord t _ _ ⟨hxy.1 _ rfl, hxy.2 _ rfl⟩)),
    fun a v => r.extend_apply 0 (a,v)⟩

lemma gate (t : ℝ) (P : A → Prop) [DecidablePred P]
    (h : ∀ a b, S.net.rel t (e a) (e b) → P a = P b)
    (hf : Echo S T (fun a : Subtype P => e a) (fun a => f a)) :
    Echo S T e (fun a v => if P a then f a v else 0) := by
  obtain ⟨K,i,j⟩ := hf
  have hP : Echo S T e (fun a _ => if P a then 1 else 0) :=
    spot t fun a b _ _ hab _ => by simp only [h a b hab]
  obtain ⟨L,u,v⟩ := hP
  refine ⟨_, u.mul i, fun a w => ?_⟩
  dsimp only
  rw [v]
  dsimp only
  split
  · rw [one_mul]
    exact j ⟨a, ‹_›⟩ w
  · rw [zero_mul]

end Echo

/-- Sum of local contributions within a window. -/
inductive Heard (T : PortLayout) (u : Set ℝ) [AddCommMonoid X] : (T.port → X) → Prop
  | zero : Heard T u (fun _ => 0)
  | spot {f t} (ht : t ∈ u) (hf : T.net.At t f) : Heard T u f
  | add {f g} (hf : Heard T u f) (hg : Heard T u g) : Heard T u (fun v => f v + g v)

lemma Heard.echo [AddCommGroup X] {u} {f : T.port → X} (hf : Heard T u f)
    (i : A → AddChar X ℂ) {e : A → S.port}
    (hi : ∀ t ∈ u, ∀ a b, S.net.rel t (e a) (e b) → i a = i b) :
    Echo S T e (fun a v => i a (-(f v))) := by
  induction hf with
  | zero => simp; exact Echo.const 1
  | @spot f t ht hf =>
    exact Echo.spot t fun _ _ _ _ h k => by rw [hi t ht _ _ h, hf _ _ k]
  | add _ _ ih jh =>
    exact (ih.mul jh).cong fun _ _ => by rw [neg_add, AddChar.map_add_eq_mul]

/-- Supply at a prescribed payment via a cost-free kernel. -/
def Sends (q : Tile X) (T : PortLayout) (f : X → T.port → ℂ) (b : ℝ) : Prop :=
  q.pay = b ∧ ∃ K : Matrix q.gen.portLayout.port T.port ℂ,
    TP (q.gen.portLayout.bank.prod T.bank) (ThermalPrice.vec K) 0 ∧ q.gen.mat * K = Matrix.of f

variable {p q : Tile X} {r : Tile Y} {f : X → T.port → ℂ} {g : Y → T.port → ℂ} {b c : ℝ}

namespace Sends

lemma via {e : A → q.gen.portLayout.port} {u : A → T.port → ℂ} (h : Echo q.gen.portLayout T e u)
    (hb : q.pay = b)
    (hf : ∀ x v k, (∀ a, k (e a) = u a v) → PhaseCost.read (q.gen.mat x) k = f x v) :
    Sends q T f b := by
  obtain ⟨K,i,j⟩ := h
  exact ⟨hb, Matrix.of fun x y => K (x,y), i.tp,
    Matrix.ext fun x y => hf x y (fun t => K (t,y)) (fun a => j a y)⟩

lemma of_made (h : Sends q T f b) (k : q.Made p) : Sends p T f b := by
  obtain ⟨a,K,i,j⟩ := h
  obtain ⟨e,L,u,v⟩ := k
  exact ⟨e.symm.trans a, L*K, (TensorBound.tp_mul u i).mono (zero_add _).le,
    by rw [← Matrix.mul_assoc, v, j]⟩

lemma rows (h : Sends q T f b) (e : Y ≃ X) : Sends (q.rows e) T (f ∘ e) b := by
  obtain ⟨a,K,i,j⟩ := h
  exact ⟨a,K,i,Matrix.ext fun x y => Matrix.ext_iff.mpr j (e x) y⟩

lemma prod (h : Sends q T f b) (k : Sends r T g c) :
    Sends (q.prod r) T (fun x v => f x.1 v * g x.2 v) (b+c) := by
  obtain ⟨rfl,K,i,j⟩ := h
  obtain ⟨rfl,L,u,v⟩ := k
  refine ⟨rfl,Matrix.of fun x v => K x.1 v * L x.2 v, ?_, ?_⟩
  · simp only [Tile.prod, Gen.prod, PortLayout.prod_bank]
    let D := (q.gen.portLayout.port × r.gen.portLayout.port) × T.port
    refine ((i.pull (f := fun x : D => (x.1.1,x.2)) ?_).mul
      (u.pull (f := fun x : D => (x.1.2,x.2)) ?_)).mono (zero_add _).le
    · exact fun _ _ _ h => ⟨h.1.1,h.2⟩
    · exact fun _ _ _ h => ⟨h.1.2,h.2⟩
  · ext x y
    change _ = Matrix.of f x.1 y * Matrix.of g x.2 y
    rw [← j, ← v]
    simp only [Tile.prod, Gen.prod, mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.of_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      mul_mul_mul_comm ..

end Sends

variable [Fintype X] [Fintype Y] {z : Profile} {d : Finset ℝ}

def Eval (z : Profile) (d : Finset ℝ) (p : Tile X) (T : PortLayout) (f : X → T.port → ℂ)
    (b : ℝ) : Prop :=
  ∃ (w : Tile Unit) (r : Tile X), Spot z d w ∧ Spot z d r ∧ (p.beside w).Made r ∧ Sends r T f b

namespace Eval

lemma couples (h : Eval z d p q.gen.portLayout q.gen.mat q.pay) : Couples z d p q := by
  obtain ⟨w,a,i,j,k,b,K,u,v⟩ := h
  exact ⟨w,a,i,j,k,b.symm,K,u,v⟩

variable [Nonempty X] [Nonempty Y] (hz : z.Tight)
include hz

lemma rows (h : Eval z d p T f b) (e : Y ≃ X) : Eval z d (p.rows e) T (f ∘ e) b := by
  obtain ⟨w,a,i,j,k,l⟩ := h
  exact ⟨w,a.rows e,i,j.rows hz e,k.rows e,l.rows e⟩

lemma prod (h : Eval z d p T f b) (k : Eval z d r T g c) :
    Eval z d (p.prod r) T (fun x v => f x.1 v * g x.2 v) (b+c) := by
  obtain ⟨w,a,i,j,s,t⟩ := h
  obtain ⟨v,e,m,n,o,l⟩ := k
  exact ⟨w.beside v,a.prod e,i.beside hz m,j.prod hz n,
    (Tile.Made.unzip ..).trans (s.prod o), t.prod l⟩

end Eval
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
