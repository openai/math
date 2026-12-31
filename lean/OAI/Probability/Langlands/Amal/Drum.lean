module

public import OAI.Probability.Langlands.Amal.Ports
public import OAI.Probability.Langlands.Amal.Tuple
public import OAI.Probability.Langlands.Amal.Rotor
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Data.Fintype.Card

/-!
# Rotor action on a finite set of slots
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac

open NumberTheory.Langlands.Ctx

namespace Drum

open NumberTheory.Langlands

abbrev Shape := Ctx Unit

variable {Λ : Type} {A : Ac.{0}} [Tensor A]
variable {s t : Shape}

omit [Tensor A] in
theorem word_append (x : Tuple Λ A) (w u) :
    x.word (w ++ u) = x.word w ≫ₐ x.word u := by
  induction w <;> simp [Tuple.word, *]

abbrev castObj (x : Tuple Λ A) : Unit → A := fun _ => x.obj
abbrev castPow (x : Tuple Λ A) (s : Shape) := s.eval (castObj x)

/-- Decorated permutation. -/
def drum (x : Tuple Λ A) (p : Iso s s) (w : s.pos → List Λ) :
    Mor (castPow x s) (castPow x s) :=
  s.shape.map (fun i => x.word (w i)) ≫ₐ (p.coh (castObj x)).hom

variable (x : Tuple Λ A)

theorem drum_mul (p q : Iso s s) (w w') :
    drum x (p.trans q) (fun i => w i ++ w' (p i)) = drum x p w ≫ₐ drum x q w' := by
  simp only [drum,word_append,Iso.coh_trans,IsoA.trans_hom,Mor.seq_assoc]
  rw [Shape.map_seq,Mor.seq_assoc]
  have k := p.coh_nat_pos (L := castObj x) (M := castObj x)
    (fun i => x.word (w' (p i))) (fun i => x.word (w' i)) (fun _ => .rfl)
  rw [← Mor.seq_assoc _ _ (q.coh _).hom,k,Mor.seq_assoc]

theorem send_drum (e : Emb s t) (p : Iso s s) (q : Iso t t)
    (w : s.pos → List Λ) (u : t.pos → List Λ)
    (lift : ∀ i, q (e i) = e (p i) ∧ u (e i) = w i)
    (away : ∀ j ∉ Set.range e, q j = j ∧ u j = []) :
    send (e.port (castObj x)) (drum x p w) = drum x q u := by
  unfold drum
  rw [send_seq]
  congr 1
  · exact send_emb (castObj x) e (fun i => x.word (w i)) (fun j => x.word (u j))
      (fun i => by rw [(lift i).2])
      (fun j hj => by rw [(away j hj).2]; rfl)
  · let d := e.split
    have k : (p.pair (.refl _)).trans d.iso = d.iso.trans q := by
      apply Iso.ext
      rintro (i|i)
      · change d.iso (.inl (p i)) = q (d.iso (.inl i))
        rw [d.spec,d.spec,(lift i).1]
      · exact (away _ (by
          rintro ⟨j,h⟩
          rw [← d.spec] at h
          cases d.iso.equiv.injective h)).1.symm
    rw [Emb.port_split _ d,send_eq]
    apply congrArg (fun z => (z.coh (castObj x)).hom) at k
    simp only [Iso.coh_trans,Iso.coh_pair,Iso.coh_refl] at k
    exact k

abbrev Fits (r : Rotor Λ) (b : s.pos ↪ ℕ) : Prop := r.On (Set.range b)

variable {r r' : Rotor Λ} {b : s.pos ↪ ℕ}

theorem destination_exists (h : Fits r b) : ∃ p : Iso s s, ∀ i, b (p i) = r.dst (b i) := by
  choose f hf using fun i => h.maps (Set.mem_range_self i)
  have hin : Function.Injective f := fun i j hij => b.injective (r.inj (by rw [← hf,← hf,hij]))
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin), fun _ => rfl⟩,hf⟩

def dest (h : Fits r b) : Iso s s := (destination_exists h).choose

theorem dest_lab (h : Fits r b) : ∀ i, b (dest h i) = r.dst (b i) :=
  (destination_exists h).choose_spec

def run (h : Fits r b) := drum x (dest h) (fun i => r.lab (b i))

theorem run_one (b : s.pos ↪ ℕ) : run x (b := b) Rotor.one_on = aid _ := by
  have e : dest (Λ := Λ) (b := b) Rotor.one_on = .refl s :=
    Iso.ext fun _ => b.injective (dest_lab ..)
  simp [run,drum,e,Iso.coh_refl,Tuple.word]

theorem run_mul (h : Fits r b) (k : Fits r' b) :
    run x (h.mul k) = run x h ≫ₐ run x k := by
  rw [run,run,run,← drum_mul]
  congr 1
  · refine Iso.ext fun i => b.injective ?_
    rw [Iso.trans_apply,dest_lab,dest_lab,dest_lab,Rotor.mul_dst]
  · funext; rw [dest_lab,Rotor.mul_lab]

/-- Extension along slot injection. -/
theorem extend {c : t.pos ↪ ℕ} {r' : Rotor Λ} (h : Fits r b) (k : Fits r' c)
    (e : Emb s t) (f : ℕ ↪ ℕ) (lab : ∀ i, c (e i) = f (b i))
    (eq : Rotor.place f r = r') :
    send (e.port (castObj x)) (run x h) = run x k := by
  subst r'
  exact send_drum x e (dest h) (dest k) _ _
    (fun i => ⟨c.injective (by rw [dest_lab,lab,lab,dest_lab,Rotor.place_dst]),
      by rw [lab,Rotor.place_lab]⟩)
    (fun j hj => by
      have no : c j ∉ f '' Set.range b := by
        rintro ⟨_,⟨i,rfl⟩,he⟩
        exact hj ⟨i,c.injective ((lab i).trans he)⟩
      exact ⟨c.injective ((dest_lab k j).trans (h.place f no).1), (h.place f no).2⟩)

abbrev solo : Shape := .leaf ()

theorem run_solo (b : solo.pos ↪ ℕ) (w : List Λ) :
    run x (b := b) (Rotor.tag_on (Set.mem_range_self ()) w) = x.word w := by
  unfold run drum
  have e : dest (b := b) (Rotor.tag_on (Set.mem_range_self ()) w) = .refl _ :=
    Iso.ext fun _ => rfl
  rw [e,Iso.coh_refl,IsoA.refl_hom,Mor.seq_aid]
  change x.word ((Rotor.tag ..).lab (b ())) = _
  simp

end Drum

end OAI.Probability.Langlands.Amal
