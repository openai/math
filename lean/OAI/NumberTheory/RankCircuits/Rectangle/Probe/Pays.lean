module
public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.RankCircuits.Flow.Motion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

variable {F : Type} [Field F] [NumberField F] {G : Setup F S}
  {C : Ctx G.flow} {v : FinEmb F p}

abbrev port (S : Scene) (p : Nat.Primes) : Ports := ⟨WLabel S, fun _ => Ainf p⟩
abbrev Sheet (S : Scene) (p : Nat.Primes) := Test (port S p)

abbrev rate (C : Ctx G.flow) (v : FinEmb F p) (t : Sheet S p C.Ω) :=
  C.Q (some ⟨p,v⟩) 0 t

/-- Incremental cost bound, spectator-robust. -/
def Pays (C : Ctx G.flow) (v : FinEmb F p) (t u : Sheet S p C.Ω) (r : ℝ) : Prop :=
  ∀ z, rate C v (t+z+u) ≤ rate C v (t+z) + r

namespace Pays

variable [Flow.Laws G.flow] {t u a b : Sheet S p C.Ω} {r s : ℝ}


omit [Flow.Laws G.flow] in
lemma relax (h : Pays C v t u r) (le : r ≤ s) : Pays C v t u s :=
  fun z => (h z).trans (by gcongr)

private lemma mono (le : t ≤ u) : rate C v t ≤ rate C v u := C.Q_mono _ _ le

lemma free (le : u ≤ t) : Pays C v t u 0 := by
  intro z
  rw [add_zero]
  exact mono (Test.add_le.mpr ⟨le_rfl,le.trans Test.fst_le⟩)

lemma smaller (h : Pays C v t u r) (le : a ≤ u) : Pays C v t a r :=
  fun z => (mono (by gcongr)).trans (h z)

lemma enlarge (h : Pays C v t u r) (le : t ≤ a) : Pays C v a u r := by
  intro z
  refine (mono ?_).trans ((h (a+z)).trans ?_)
  · exact add_le_add Test.snd_le le_rfl
  · exact add_le_add (mono (Test.add_le.mpr ⟨le.trans Test.fst_le,le_rfl⟩)) le_rfl

omit [Flow.Laws G.flow] in
lemma add (h : Pays C v t a r) (k : Pays C v t b s) : Pays C v t (a+b) (r+s) := by
  intro z
  rw [← add_assoc, add_assoc t z a]
  refine (k (z+a)).trans ?_
  rw [← add_assoc, ← add_assoc]
  exact add_le_add (h _) le_rfl


lemma step (h : Pays C v t a r) (k : Pays C v (t+a) b s) : Pays C v t b (r+s) := by
  intro z
  refine (mono ?_).trans ((k z).trans ?_)
  · exact add_le_add (add_le_add Test.fst_le le_rfl) le_rfl
  · rw [add_right_comm t a z, ← add_assoc]
    exact add_le_add (h _) le_rfl

lemma chain (h : Pays C v t a r) (k : Pays C v a b s) : Pays C v t b (r+s) :=
  h.step (k.enlarge Test.snd_le)

lemma then_free (h : Pays C v t a r) (k : Pays C v a b 0) : Pays C v t b r := by
  rw [← add_zero r]; exact h.chain k

lemma after_free (h : Pays C v t a 0) (k : Pays C v a b s) : Pays C v t b s := by
  rw [← zero_add s]; exact h.chain k

lemma sum {ι : Type*} {f : ι → Sheet S p C.Ω} {g : ι → ℝ}
    (h : ∀ i, Pays C v t (f i) (g i)) (s : Finset ι) :
    Pays C v t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact free Test.nonneg
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h _).add ih

lemma gratis {ι : Type*} {f : ι → Sheet S p C.Ω}
    (h : ∀ i, Pays C v t (f i) 0) (s : Finset ι) :
    Pays C v t (∑ i ∈ s, f i) 0 := by simpa using sum h s

end Pays


abbrev Attest (C : Ctx G.flow) (v : FinEmb F p) (t : Sheet S p C.Ω) (w : World S p C.Ω) :=
  Sound C ⟨p,v⟩ 0 t 0 w

lemma attest [Probing G] (C : Ctx G.flow) (v : FinEmb F p) (t) : ∃ w, Attest C v t w :=
  Probing.sound C ⟨p,v⟩ 0 t 0 fun _ => le_rfl

structure Checks (C : Ctx G.flow) (v : FinEmb F p)
    (u : Sheet S p C.Ω) (R : World S p C.Ω → Prop) : Prop where
  forces {t w} : Attest C v t w → (∀ r ∈ u, r ∈ t) → R w
  free {t w} : Attest C v t w → R w → Pays C v t u 0

namespace Checks
variable {a b : Sheet S p C.Ω} {R T : World S p C.Ω → Prop}

lemma iff (h : Checks C v a R) (e : ∀ w, R w ↔ T w) : Checks C v a T :=
  (funext (fun w => propext (e w))) ▸ h

lemma forces_self (h : Checks C v a R) {w} (att : Attest C v a w) : R w :=
  h.forces att fun _ => id


lemma implies [Probing G] (h : Checks C v a R) (k : Checks C v b T)
    (l : ∀ w, R w → T w) : Pays C v a b 0 := by
  obtain ⟨w,att⟩ := attest C v a
  exact k.free att (l w (h.forces_self att))

lemma add (h : Checks C v a R) (k : Checks C v b T) :
    Checks C v (a+b) (fun w => R w ∧ T w) where
  forces att sub :=
    ⟨h.forces att (fun r m => sub r (Test.mem_add.mpr (.inl m))),
     k.forces att (fun r m => sub r (Test.mem_add.mpr (.inr m)))⟩
  free att p := (add_zero (0 : ℝ)) ▸ (h.free att p.1).add (k.free att p.2)

lemma sum [Flow.Laws G.flow] {ι : Type*} [Fintype ι]
    {f : ι → Sheet S p C.Ω} {r : ι → World S p C.Ω → Prop}
    (h : ∀ i, Checks C v (f i) (r i)) :
    Checks C v (∑ i, f i) (fun w => ∀ i, r i w) where
  forces att sub i :=
    (h i).forces att (fun a m => sub a (Test.mem_sum.mpr ⟨i, Finset.mem_univ _, m⟩))
  free att k := Pays.gratis (fun i => (h i).free att (k i)) _

lemma probe {l : WLabel S} {d} {f : C.Ω → Ainf p} :
    Checks C v (.probe d l f) (fun w => w.Hit l 0 d f) where
  forces att sub := by
    simpa only [sub_zero] using att.probe (sub _ (Test.mem_probe.mpr rfl))

  free att k z := by
    simpa only [Nat.sub_self, Nat.cast_zero, zero_mul] using
      att.add_probe z d l f 0 0 l.k le_rfl (by simp) (by rw [sub_zero]; exact k)
        (by simpa only [neg_zero, sub_zero])

end Checks
end OAI.NumberTheory.RankCircuits.WPrism
