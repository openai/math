module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Reception

/-!
# The joint ticket

Archimedean labels, respecting the diagonal. Existence equivalent to
the Gateway test. No uniqueness needed here.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel

open Wall Wall.Duo Campaign MGL MulOpposite

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {Ω : Set (Offset S.n F)} {k : Jordan (Offset.Haar S.n F S.b)}

lemma rotate (hk : Ω.Nonempty) (g : (l.roster Unit).JAll)
    (z : l.Imprint Ω) (b : B) (k : Jordan (Offset.Haar S.n F S.b)) :
    letI := (l.imprint hk).action
    letI := l.action
    (ticketed l Ω k).label (op g • z) b = op (g b.2) • (ticketed l Ω k).label z b := by
  rcases b with ⟨_|_, ⟨⟩⟩
  · rfl
  · let w := Offset.adel (z.g ())
    let a := insertPrime (l.localize (g ()))
    have c : Commute w⁻¹ a⁻¹ := by
      have h : Commute a w := insertPrime_commute _ rfl
      exact h.symm.inv_left.inv_right
    change w⁻¹ • a⁻¹ • z.left () = a⁻¹ • w⁻¹ • z.left ()
    rw [← mul_smul, ← mul_smul, c.eq]

variable {y : ℕ → S.QuakeShape} {I : Type*} {s : Spire l}
  {r : Station I l y} {A : Badges} {a : Airspace s} (h : Swivel r A a)

def Ticket (k : Jordan (Offset.Haar S.n F S.b))
    {i} (x : r.poses A i) (z : l.Imprint Ω) : Prop :=
  z ∈ (ticketed l Ω k).support ∧
    (ticketed l Ω k).label z = h.watch.label h.views i x

variable {i : I} {x : r.poses A i}

lemma has_ticket {g} (hk : ↑k ⊆ Ω) (hg : g ∈ k)
    (e : h.view.label h.views.mem x (true,()) =
      (Offset.adel g)⁻¹ • h.view.label h.views.mem x (false,())) :
    ∃ z : l.Imprint Ω, h.Ticket k x z := by
  refine ⟨⟨fun _ => h.view.label h.views.mem x (false,()),fun _ => g,hk hg⟩,hg,?_⟩
  apply funext
  rintro ⟨_|_,⟨⟩⟩
  · rfl
  · exact e.symm

lemma linked_ticket {t} (hk : ↑k ⊆ Ω) (hx : x.Linked s.x s.y s.w t k) :
    ∃ z : l.Imprint Ω, h.Ticket k x z :=
  let ⟨_,_,_,hg,e,_⟩ := hx
  h.has_ticket hk hg e

variable (st : s.Stays (r.v i))

lemma gateway_ticket (hk : ↑k ⊆ Ω)
    (hx : s.Gateway k (h.pair st x).1 (h.pair st x).2) :
    ∃ z : l.Imprint Ω, h.Ticket k x z := by
  obtain ⟨g,hg,e⟩ := hx
  rw [h.pair_left_label, h.pair_right_label] at e
  exact h.has_ticket hk hg e

variable {h} {z : l.Imprint Ω}

lemma Ticket.left (t : h.Ticket k x z) : z.left () = (h.pair st x).1.label := by
  rw [h.pair_left_label]
  exact congrFun t.2 (false,())

lemma Ticket.right (t : h.Ticket k x z) : z.right () = (h.pair st x).2.label := by
  rw [h.pair_right_label]
  exact congrFun t.2 (true,())

lemma Ticket.gateway (t : h.Ticket k x z) :
    s.Gateway k (h.pair st x).1 (h.pair st x).2 := by
  refine ⟨z.g (),t.1,?_⟩
  rw [← t.right, ← t.left]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
