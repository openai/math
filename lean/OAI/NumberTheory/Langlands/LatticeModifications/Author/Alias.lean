module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires

/-!
# Transport of awards at an angle change

Here we're over a fixed gear family. If every coupon in the target quote
has a corresponding coupon in the source (with uniformity on tiers),
then source payments also pay in the target. To transport *full*
payment we can use one of:

1. Coupons match both ways, cash scales comparable. This is especially
   useful for ordinary rotations.
2. Cash scales and values equal.
3. A sandwich: every deep source coupon has a mate in the target, and
   deep coupons already give full value in the source.

Such an argument automatically still works with spectators provided
the crate economics are healthy.

Result: transport of funding.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Custodian Epic Mirror Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {X : Wire g} {S T : Type*}
variable {p : Crate U g S X} {q : Crate U g T X} {a : S → ℝ} {b : T → ℝ}

def Faces (p : Crate U g S X) (a : S → ℝ) (q : Crate U g T X) (b : T → ℝ) : Prop :=
  ∀ n, ∃ m, ∀ᶠ i in U.f,
    (p.stall i).width = (q.stall i).width ∧ (p.stall i).mass = (q.stall i).mass ∧
    ∀ y ∈ (q.stall i).tier n, ∃ x ∈ (p.stall i).tier m,
      (p.stall i).seed x = (q.stall i).seed y ∧
      a ((p.stall i).tag x) = b ((q.stall i).tag y)


lemma Faces.pays (h : Faces p a q b) {A} (s : p.Pays a A) : q.Pays b A := by
  intro n ε he
  obtain ⟨m,h⟩ := h n
  filter_upwards [h, s m ε he] with i h s y hy
  obtain ⟨hw,hm,hh⟩ := h
  obtain ⟨x,hx,r,t⟩ := hh y hy
  unfold Stall.bill Stall.slice
  rw [← r, ← t, ← hw, ← hm]
  exact s x hx

lemma Faces.wr (h : Faces p a q b) (F : Wire g) : Faces (p.wr F) a (q.wr F) b := by
  intro n
  obtain ⟨m,h⟩ := h n
  refine ⟨m,h.mono fun i h => ⟨h.1,h.2.1,fun y hy => ?_⟩⟩
  obtain ⟨x,hx,e,t⟩ := h.2.2 y hy
  exact ⟨x,hx,congrArg (fun x => (g i).c.wr x (F i)) e,t⟩


def Sized (p : Crate U g S X) (q : Crate U g T X) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in U.f, p.cash i ≤ K * q.cash i

lemma Sized.below (h : Sized p q) {A B} (s : p.Below A B) : q.Below A B := by
  obtain ⟨K,hk,h⟩ := h
  rw [Crate.below_iff] at s ⊢
  intro ε he
  filter_upwards [h, s _ (div_pos he hk)] with i hi si
  rw [div_le_iff₀ (p.cash_pos i)] at si
  rw [div_le_iff₀ (q.cash_pos i)]

  refine si.trans ((mul_le_mul_of_nonneg_left hi (div_pos he hk).le).trans ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']

lemma sized_of_eq (e : p.cash =ᶠ[U.f] q.cash) : Sized p q :=
  ⟨1, one_pos, e.mono fun _ hi => (by rw [one_mul, hi])⟩


structure Alias (p : Crate U g S X) (a : S → ℝ)
    (q : Crate U g T X) (b : T → ℝ) : Prop where
  full {A} : p.Full a A → q.Full b A
  full_wr {F : Wire g} {A} : Light U F → (p.wr F).Full a A → (q.wr F).Full b A

namespace Alias

private lemma full_sandwich (h : Faces p a q b)
    {Z : Type*} {d : Crate U g Z X} {c}
    (hd : Faces q b d c) (k : Sized d q)
    (fills : ∀ A, p.Full a A → d.Full c A) {A} (s : p.Full a A) : q.Full b A :=
  ⟨h.pays s.pays,fun B t => k.below ((fills A s).spans B (hd.pays t))⟩

lemma sandwich (h : Faces p a q b)
    {Z : Type*} {d : Crate U g Z X} {c}
    (hd : Faces q b d c) (k : Sized d q)
    (fills : Alias p a d c) : Alias p a q b where
  full := full_sandwich h hd k (fun _ => fills.full)
  full_wr hf := full_sandwich (h.wr _) (hd.wr _) k (fun _ => fills.full_wr hf)

lemma both (h : Faces p a q b) (h' : Faces q b p a)
    (k : Sized p q) : Alias p a q b :=
  sandwich h h' k ⟨id,fun _ => id⟩

private lemma full_price (h : Faces p a q b) (e : p.cash =ᶠ[U.f] q.cash)
    (hp : p.Healthy) (hq : q.Healthy)
    (ha : p.Room a) (hb : q.Room b) (v : p.value a = q.value b)
    {A} (s : p.Full a A) : q.Full b A := by
  refine (h.pays s.pays).full (hq.reaches_value hb) ?_
  rw [← v]
  intro ε he
  have t : Tendsto (q.cost A) U.f (𝓝 (p.value a)) :=
    (s.limit hp ha).congr' (e.mono fun i hi => by
      unfold Crate.cost
      rw [hi])
  exact t.eventually (ge_mem_nhds (by linarith))

lemma price (h : Faces p a q b) (e : p.cash =ᶠ[U.f] q.cash)
    (hp : p.Healthy) (hq : q.Healthy)
    (ha : p.Room a) (hb : q.Room b) (v : p.value a = q.value b) :
    Alias p a q b where
  full := full_price h e hp hq ha hb v
  full_wr hf := full_price (h.wr _) e (hp.wr hf) (hq.wr hf) ha hb
    (by rwa [hp.value_wr hf ha, hq.value_wr hf hb])

end Alias


def written {Y : Wire g} (p : Crate U g S X) (f : ∀ i, Mor (X i) (Y i)) : Register U g S Y :=
  ⟨fun i => ⟨X i,f i,p.stall i⟩⟩

structure Portable (p : Register U g S X) (a : S → ℝ)
    (q : Register U g T X) (b : T → ℝ) : Prop where
  full {A} : p.Full a A → q.Full b A
  funded {L F x} : Funded p L a F x → Funded q L b F x

lemma Alias.portable (h : Alias p a q b) {Y : Wire g} (f : ∀ i, Mor (X i) (Y i)) :
    Portable (written p f) a (written q f) b where
  full := h.full
  funded s := by
    obtain ⟨A,t,s⟩ := s
    exact ⟨A,t,h.full_wr (t.mono fun _ hi => hi.rank) s⟩


/-- Restricting to a subtier. -/
def retier (p : Crate U g S X) (d : ∀ i, ℕ → Set (p.stall i).Pose) : Crate U g S X :=
  ⟨fun i => { p.stall i with tier := d i }⟩

variable {d : ∀ i, ℕ → Set (p.stall i).Pose}

lemma retier_faces (hd : ∀ i n, d i n ⊆ (p.stall i).tier n) :
    Faces p a (retier p d) a :=
  fun n => ⟨n,.of_forall fun i => ⟨rfl,rfl,fun y hy => ⟨y,hd i n hy,rfl,rfl⟩⟩⟩

lemma retier_healthy (hd : ∀ i n, d i n ⊆ (p.stall i).tier n)
    (hm : ∀ i, Monotone (d i)) (hp : p.Healthy) :
    (retier p d).Healthy where
  ci := hp.ci
  ordered := hm
  mass := hp.mass
  bound n := by
    obtain ⟨C,h⟩ := hp.bound n
    exact ⟨C,h.mono fun i hi _ hy => hi _ (hd i n hy)⟩
  solvent t ht := by
    obtain ⟨E,h,k⟩ := hp.solvent t ht
    exact ⟨E,(retier_faces hd).pays h,k⟩

lemma retier_alias (hd : ∀ i n, d i n ⊆ (p.stall i).tier n)
    (hm : ∀ i, Monotone (d i)) (hp : p.Healthy) (ha : p.Room a)
    (hv : (retier p d).value a = p.value a) :
    Alias p a (retier p d) a :=
  Alias.price (retier_faces hd) .rfl hp (retier_healthy hd hm hp) ha ha hv.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Author
