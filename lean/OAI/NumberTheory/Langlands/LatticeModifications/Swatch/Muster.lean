module

public import OAI.NumberTheory.Langlands.LatticeModifications.Swatch.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board.BoardBill
import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board.BillProof

/-!
# Paying a swatch

Both invoices interpreted on a common board on the colors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Swatch

open Subunion Peak

variable {X : Type}
variable {α : Type} {a : Regalia α}
variable {σ : Type} {L : Lab σ} {d : Direction L}
variable (p : Invoice d) (U : p.I → Set X)

def charge (x : X) := ∑ i ∈ p.s, (U i).indicator (fun _ => p.weight i) x

section One

variable (K : Swatch X)
variable {Q : Desk} (b : Board a Q K.Color)

def entry : (b.bill K.t).Entry p := ⟨fun i => K.mark (U i)⟩

lemma weight (h : ∀ i ∈ p.s, U i ∈ K.coins) (x : X) :
    (entry p U K b).weight (K.dye x) = charge p U x := by
  apply Finset.sum_congr rfl
  intro i hi
  change (K.mark (U i)).indicator (fun _ => p.weight i) _ = _
  have := K.dye_mark (h i hi) x
  unfold Set.indicator
  split <;> split <;> first | rfl | exact False.elim (by aesop)

end One

variable {τ : Type} {M : Lab τ} {e : Direction M}
variable (q : Invoice e) (V : q.I → Set X)

noncomputable def muster : Swatch X := by
  classical
  exact ⟨p.s.image U ∪ q.s.image V⟩

variable {K : Swatch X}

def Musters (K : Swatch X) :=
  ∀ c, c ∈ K.coins ↔ (∃ i ∈ p.s, U i = c) ∨ (∃ j ∈ q.s, V j = c)

lemma musters : Musters p U q V (muster p U q V) := by
  classical
  intro c
  simp [muster]

variable {p q U V}

lemma Musters.left (h : Musters p U q V K) (i) (hi : i ∈ p.s) :
    U i ∈ K.coins := (h _).mpr (.inl ⟨i,hi,rfl⟩)

lemma Musters.right (h : Musters p U q V K) (i) (hi : i ∈ q.s) :
    V i ∈ K.coins := (h _).mpr (.inr ⟨i,hi,rfl⟩)

open Wall Supply Lab

variable {R : Roster} {S : Shape R} {F G J : Face}
  {P : Counter S G} {Q : Counter S J} {m : Mount S F}
  {s : Saddle m P Q}

lemma Musters.balanced [TopologicalSpace X] {p : Invoice P.dir} {q : Invoice Q.dir} {U V}
    (h : Musters p U q V K) {hx hy c} (g : s.Good hx hy c)
    {k} (hom : a.Homog k)
    (b : Board a m.Q.desk K.Color) {r δ : ℝ}
    (paid : Board.Paid m.Q.dir b K.t r (m.Q.hor (m.inlet G (qr hx))))
    (hp : b.Posted (entry p U K b) (g.left.good.deskHom g.mount.healthy))
    (hq : b.Posted (entry q V K b) (g.right.good.deskHom g.mount.healthy))
    (cl : ∀ c ∈ K.coins, IsClopen c)
    {D : Type} {f : D → X} (hf : DenseRange f)
    (dis : ∀ d, ‖charge p U (f d) - charge q V (f d)‖ ≤ δ) :
    Peak.Balanced g p q ⟨tag a k,r⟩ δ := by
  refine .inr ⟨_,_,_,paid.bill_valid hp hq ?_ hom,hp.good,hq.good,?_⟩
  · intro j hj
    obtain ⟨c,hc,mem⟩ := K.cover hj
    rcases (h c).mp hc with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact .inl ⟨i,hi,mem⟩
    · exact .inr ⟨i,hi,mem⟩
  · intro j hj
    obtain ⟨d,rfl⟩ := K.instance_of_color cl hj hf
    rw [weight _ _ _ _ h.left,weight _ _ _ _ h.right]
    exact dis d

end OAI.NumberTheory.Langlands.LatticeModifications.Swatch
