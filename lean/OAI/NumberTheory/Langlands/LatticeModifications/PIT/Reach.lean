module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Haul
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Span
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Dynamic kite steps at evolving fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Haul Supply Filter Sack
open scoped Topology

variable {I : Type} {M : Machine I} (s : Station I)

@[instance_reducible]
def Stamp.sack (a : Stamp M) : Sack M := uniform a.batch 0 a.mark

/-- Allow low marker. -/
structure Stamp.Ticket (a : Stamp M) (t : ℝ) : Prop where
  mark : ∀ᶠ i in s.U.f, (a.mark i).slots = s.F.slots ∧ s.Gate (a.mark i)
  spare : RoleSpare s.U a.text
  allowed : Allowed s.U s.K s.F a.text
  tends : Tendsto (a.scale s) s.U.f (𝓝 t)

namespace Kite

/-- Marker assignments for the three corners. -/
structure Flags {a b : Stamp M} (k : Kite M a b) where
  mid : ∀ i, (k.mid i).idx → Marker
  left : ∀ i, (k.left i).idx → Marker
  right : ∀ i, (k.right i).idx → Marker

variable {a b : Stamp M} {k : Kite M a b}

def Flags.Center (g : k.Flags) : Sack M := ⟨k.mid,0,g.mid⟩
def Flags.Left (g : k.Flags) : Sack M := ⟨k.left,0,g.left⟩
def Flags.Right (g : k.Flags) : Sack M := ⟨k.right,0,g.right⟩

structure Range (k : Kite M a b) (t : ℝ) (r : Region M)
    (F : (I → Tokens) → Prop) (g : k.Flags) : Prop where
  support : k.Rig fun f => f.Uses s.U r
  field {Y} : s.Before Y a.text → s.Before Y b.text →
    (∀ᶠ i in s.U.f, (Y i).Regular) → F Y
  center : g.Center.Sailed s 0 t
  left : g.Left.Sailed s 0 t
  right : g.Right.Sailed s 0 t
  la : Arc s F a.sack g.Left k.la
  rb : Arc s F b.sack g.Right k.rb
  lm : Arc s F g.Center g.Left k.lm
  rm : Arc s F g.Center g.Right k.rm

def Reaches (B : Provider M) :=
  ∀ ⦃a b : Stamp M⦄ ⦃t : ℝ⦄ ⦃r : Region M⦄,
    a.Ticket s t → b.Ticket s t → High s a.mark →
    (High s b.mark ∨
      (∀ᶠ i in s.U.f, (s.K i).key (a.mark i).addr < (s.K i).key (b.mark i).addr)) →
    BankZone s.U r → ∃ F g, (B a b r).Range s t r F g

def Mill.Dynamic (f : Mill) :=
  ∀ {I} {M : Machine I} {s : Station I} {p : Lamps M},
    Aboard s p → Reaches s (f.provider s M)

end Kite

variable {s} {t : ℝ}
namespace Stamp

variable {a : Stamp M}

theorem Scaled.ticket (h : Scaled s a t) : Ticket s a t :=
  ⟨h.mark.mono (fun _ q => ⟨q.1.1,q.2⟩),h.spare,h.allowed,h.tends⟩

theorem Scaled.high (h : Scaled s a t) : High s a.mark :=
  h.mark.mono (fun _ q => q.1.2.1)

theorem Ticket.moment (h : Ticket s a t) (pad : 0 ≤ s.pad) :
    Moment s a.batch 0 0 a.mark t where
  near := .from_approach (.const (s.F.supports_zero)) pad
  deck := by
    filter_upwards [h.mark] with i ok
    refine ⟨fun j => ?_,ok⟩
    dsimp only [batch]
    rw [Batch.word_term]
    exact ⟨rfl,Kit.marked_word _ _,Marker.width _⟩
  allowed := by simpa [batch] using h.allowed
  spare := by simpa [batch] using h.spare
  mass := h.tends.congr' (.of_forall fun i => by simp [batch, scale, mul_comm])

theorem Ticket.sailed (h : Ticket s a t) (pad : 0 ≤ s.pad) :
    a.sack.Sailed s 0 t := (h.moment pad).sailed

end Stamp

namespace Kite

variable {B : Provider M} {p : Lamps M} {a b : Stamp M} {r : Region M}

theorem Reaches.range (h : Reaches s B)
    (u : a.Scaled s t) (v : b.Scaled s t) (k : BankZone s.U r) :
    ∃ F g, (B a b r).Range s t r F g :=
  h u.ticket v.ticket u.high (.inl v.high) k

variable [Crosswind]

private theorem Reaches.arrive (h : Reaches s B)
    (hp : Aboard s p) (u : a.Scaled s t) (v : b.Scaled s t) (k : BankZone s.U r)
    (x d) (hd : Draftable s x d) (ad : a.Fits s d) (bd : b.Fits s d) :
    (B a b r).Rig fun {y z} f =>
      Swarm s x (y.mul d) ∧ Swarm s x (z.mul d) ∧ (f.wr d).Neutral s p ∧
      ∀ P : Plate p, Squeeze s x x P P → (f.wr d).Fills s P P := by
  obtain ⟨F,g,R⟩ := h.range u v k
  obtain ⟨w,n,hf⟩ := hd.freight
  have m := R.field ad bd hd.regular
  have ok {y z : Sack M} {f : Tape M y.box z.box}
      (l : Arc s F y z f) (sy : y.Sailed s 0 t) (sz : z.Sailed s 0 t)
      (ey : y.year = 0) (ez : z.year = 0) :=
    let a := sy.wr hf (l.left m) (by simpa [ey] using n : Near s _ x)
    let b := sz.wr hf (l.right m) (by simpa [ez] using n : Near s _ x)
    And.intro (a.swarm hd.white) (And.intro (b.swarm hd.white)
      ((l.wr sy.clean sz.clean hf m).arrives hp hd.white a b))
  exact ⟨ok R.la (u.ticket.sailed hp.pad) R.left rfl rfl,
    ok R.lm R.center R.left rfl rfl,
    ok R.rb (v.ticket.sailed hp.pad) R.right rfl rfl,
    ok R.rm R.center R.right rfl rfl⟩

theorem Reaches.spans (h : Reaches s B) (hp : Aboard s p) : Spans s p B where
  support u v k := by obtain ⟨_,_,R⟩ := h.range u v k; exact R.support
  firm u v k x d hd ad bd := by
    obtain ⟨e,f,g,l⟩ := h.arrive hp u v k x d hd ad bd
    exact ⟨⟨e.1,e.2.1,e.2.2.1⟩,⟨f.1,f.2.1,f.2.2.1⟩,
      ⟨g.1,g.2.1,g.2.2.1⟩,⟨l.1,l.2.1,l.2.2.1⟩⟩
  lifts u v k x d hd ad bd P s := by
    obtain ⟨e,f,g,l⟩ := h.arrive hp u v k x d hd ad bd
    exact ⟨e.2.2.2 P s,f.2.2.2 P s,g.2.2.2 P s,l.2.2.2 P s⟩

theorem Mill.Dynamic.wide {f : Mill} (h : f.Dynamic) : f.Wide :=
  fun hp => (h hp).spans hp

end Kite

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
