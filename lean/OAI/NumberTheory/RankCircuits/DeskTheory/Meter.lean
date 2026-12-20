module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Decode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

section

variable {x y : Config S K Ω} {h : ℝ} {p : Ω → α}

/-- The port signal is available. -/
structure Plug (h : ℝ) (x : Config S K Ω) (p : Ω → α) : Prop where
  valid : x.Valid
  port : x.Holds (S.core h) p

/-- Installing the exact part. -/
def stage (x : Config S K Ω) (p : Ω → α) (t : Test P α) :=
  x + pull p (manifest S K t)

omit [NumberField K]

lemma Plug.add (hx : Plug h x p) (hy : y.Good) : Plug h (x+y) p :=
  ⟨hx.valid.add hy, hx.port.add⟩

lemma Plug.stage (hx : Plug h x p) (t : Test P α) : Plug h (stage x p t) p :=
  hx.add ((good_pull _).mpr (good_manifest _ _ _))

lemma Plug.legit (hx : Plug h x p) (w : Tape P α) : Legit h x (Tape.pull p w) := by
  refine ⟨hx.valid, ?_⟩
  intro q hq
  obtain ⟨r,_,rfl⟩ := (Tape.pull_mem ..).mp hq
  exact hx.port.comp r.f

@[simp] lemma stage_zero : stage x p (0 : Test P α) = x := by simp [stage]

lemma stage_add (t u : Test P α) : stage x p (t+u) = stage (stage x p t) p u := by
  simp [stage,add_assoc]

lemma stage_exact (d) (f : α → β) :
    stage x p (Test.exact d f : Test P α) = x + send d (f ∘ p) := by
  rw [stage, manifest_exact, pull_send]

lemma stage_probe (d) (l : P.Label) (f : α → P.Val l) :
    stage x p (.probe d l f) = x := by simp [stage]

lemma stage_holds {t : Test P α} {d} {f : α → β} (g : Read.exact d f ∈ t) :
    (stage x p t).Holds (S.core d) (f ∘ p) :=
  ((manifest_holds S K g).pull p).add_left

lemma Plug.recover [Finite Ω] (hx : Plug h x p) {t : Test P α}
    {d} {f : α → β} (hd : h ≤ d) (g : t.Determines d f) :
    RD (Proof.stage x p t) (S.core d) (f ∘ p) := by
  apply RD.separated
  intro i j ne
  have : ¬ t.Agree d (p i) (p j) := fun a => ne (g a)
  unfold Test.Agree at this
  push Not at this
  obtain ⟨e,he,A,u,m,n⟩ := this
  exact ⟨A,u ∘ p, RD.between (RD.holds ((hx.stage t).port.comp u))
    (RD.holds (stage_holds m)) hd he,n⟩

end

namespace Lab

variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

/-- Price of tests installed with a plug. -/
def meter (h : ℝ) (x : Config S K Ω) (p : Ω → α) (t : Test P α) :=
  L.cost h (stage x p t) (Tape.pull p (tape t))

variable {x y : Config S K Ω} {h : ℝ} {p : Ω → α} {t u : Test P α}

lemma meter_plain (hx : Plug h x p) (ht : tape t = 0) :
    L.meter h x p t = C.cost v (stage x p t) := by
  rw [meter, ht, map_zero, L.base h (hx.stage t).valid]

lemma meter_add (hx : Plug h x p) (t u : Test P α) :
    L.meter h x p t ≤ L.meter h x p (t+u) := by
  have g := (hx.stage (t+u)).legit (tape (t+u))
  unfold meter
  rw [stage_add,map_add,map_add] at g ⊢
  exact L.mono ((hx.stage t).legit _) g

lemma meter_add_plain (ht : tape t = 0) (u : Test P α) :
    L.meter h x p (t+u) = L.meter h (stage x p t) p u := by
  simp [meter,stage_add,ht]

lemma meter_same (hx : Plug h x p) (hy : Plug h y p) (m : Match x y) (t : Test P α) :
    L.meter h x p t = L.meter h y p t :=
  L.same ((hx.stage t).legit _) ((hy.stage t).legit _) (m.add_right _)

lemma meter_anchor {k : ℝ} (hx : Plug h x p) (hy : Plug k x p) (t : Test P α) :
    L.meter h x p t = L.meter k x p t :=
  L.anchor ((hx.stage t).legit _) ((hy.stage t).legit _)

lemma meter_recover (hx : Plug h x p) {d} {f : α → β}
    (hr : RD (stage x p t) (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.exact d f) = L.meter h x p t := by
  unfold meter
  rw [map_add, tape_exact, add_zero]
  apply L.same ((hx.stage _).legit _) ((hx.stage _).legit _)
  rw [stage_add,stage_exact]
  exact hr.cert.symm

lemma meter_query (d l f) :
    L.meter h x p (t + Test.probe d l f) =
      L.cost h (stage x p t) (Tape.pull p (tape t) + Tape.read d l (f ∘ p)) := by
  rw [meter,stage_add,stage_probe,map_add,tape_probe,map_add,Tape.pull_read]

lemma meter_probe_free (hx : Plug h x p) {d l} {f : α → P.Val l}
    (hp : (stage x p t).Holds (S.core d) (f ∘ p)) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p t := by
  rw [meter_query]
  exact L.exact ((hx.stage t).legit _) ((hx.stage t).port.comp f) hp

lemma meter_probe_exact (hx : Plug h x p) (t : Test P α) (d l f) :
    L.meter h x p (t + Test.probe d l f) ≤ L.meter h x p (t + Test.exact d f) := by
  apply (L.meter_add hx _ (Test.exact d f)).trans
  rw [add_right_comm]
  exact L.meter_probe_free hx (stage_holds (by simp))

lemma meter_majorant (t : Test P α) :
    ∃ u : Test P α, tape u = 0 ∧
      ∀ {h} {x : Config S K Ω} {p}, Plug h x p → ∀ a,
        L.meter h x p (a+t) ≤ L.meter h x p (a+u) := by
  induction t using test_cases with
  | zero => exact ⟨_,map_zero _,fun _ _ => le_rfl⟩
  | add t t' ih ik =>
    obtain ⟨u,hu,g⟩ := ih
    obtain ⟨u',hu',g'⟩ := ik
    refine ⟨u+u', by simp [hu,hu'], fun hx a => ?_⟩
    rw [← add_assoc]
    apply (g' hx _).trans
    rw [add_right_comm, add_comm u u', ← add_assoc]
    exact g hx _
  | exact => exact ⟨_,tape_exact _ _,fun _ _ => le_rfl⟩
  | probe d l f => exact ⟨_,tape_exact _ _, fun hx a => L.meter_probe_exact hx a d l f⟩

omit [Finite Ω] [Nonempty Ω] in
lemma tape_has (p : Ω → α) {d l f} (hf : Read.probe d l f ∈ t) :
    (⟨d,l,f ∘ p⟩ : Query P Ω) ∈ Tape.pull p (tape t) :=
  (Tape.pull_mem ..).mpr ⟨_,tape_contains hf,rfl⟩

lemma meter_can (hx : Plug h x p) {r} (g : t.Can r) (hd : h ≤ r.depth) (a : Test P α) :
    L.meter h x p (t+a+{r}) ≤ L.meter h x p (t+a) := by
  induction g generalizing a with
  | @determined r hg =>
    have rd : RD (stage x p (t+a)) (S.core r.depth) (r.fn ∘ p) := by
      rw [stage_add]; exact (hx.recover hd hg).add
    rcases r with ⟨d,_|l,f⟩
    · exact (L.meter_recover hx rd).le
    · exact (L.meter_probe_exact hx _ d l f).trans (L.meter_recover hx rd).le
  | @givenProbe d e l f hde hg =>
    change L.meter _ _ _ (_ + Test.probe d l f) ≤ _
    rw [meter_query]
    exact L.shallow ((hx.stage _).legit _) (tape_has _ (Test.mem_add.mpr (.inl hg))) hde
  | @subProbe d l f g _ _ i j =>
    change L.meter _ _ _ (_ + Test.probe d l (f-g)) ≤ _
    apply (L.meter_add hx _ (Test.probe d l f + Test.probe d l g)).trans
    rw [add_right_comm, meter_query]
    have r : (f-g) ∘ p = f ∘ p - g ∘ p := rfl
    rw [r]
    apply (L.diff ((hx.stage _).legit _) (tape_has _ (by simp)) (tape_has _ (by simp))).trans
    apply le_trans _ (i hd a)
    simpa [meter, Test.probe, add_assoc] using j hd (a + Test.probe d l f)

lemma meter_mono (hx : Plug h x p) (g : u ≤ t) (hd : ∀ r ∈ u, h ≤ r.depth) :
    L.meter h x p u ≤ L.meter h x p t := by
  apply (L.meter_add hx _ t).trans
  rw [add_comm]
  induction u using Test.induction with
  | zero => simp
  | step r u ih =>
    have m : r ∈ ({r} + u) := by simp
    rw [add_comm _ u, ← add_assoc]
    exact (L.meter_can hx (g m) (hd r m) u).trans
      (ih (Test.add_le.mp g).2 (fun _ k => hd _ (by simp [k])))

variable [Finite Ω'] [Nonempty Ω']

lemma meter_iso (hx : Plug h x p) (E : Ω' ≃ Ω)
    (e : β → α) {p' : Ω' → β} (hp : e ∘ p' = p ∘ E) (t : Test P α) :
    L.meter h (Config.pull E x) p' (t.pull e) = L.meter h x p t := by
  unfold meter
  rw [← L.pull ((hx.stage t).legit _) E]
  rw [stage, stage, manifest_pull, map_add, Config.pull_pull, Config.pull_pull,
    tape_pull, Tape.pull_pull, Tape.pull_pull, hp]

lemma meter_prod (hx : Plug h x p) {y : Config S K Ω'} {q : Ω' → β} (hy : Plug h y q)
    (t : Test P α) (u : Test P β) :
    L.meter h (x.prod y) (Prod.map p q) (t.pull Prod.fst + u.pull Prod.snd) =
      L.meter h x p t + L.meter h y q u := by
  unfold meter
  rw [← L.prod ((hx.stage t).legit _) ((hy.stage u).legit _)]
  simp only [stage, Config.prod, Tape.prod, map_add, manifest_pull, tape_pull,
    Config.pull_pull, Tape.pull_pull]
  rw [add_add_add_comm]
  rfl

lemma meter_convex {z : Config S K Ω}
    (hx : Plug h x p) (hy : Plug h y p) (hz : Plug h z p)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (m : Mix s x y z)
    (t u : Test P α) (a b : ℝ) :
    L.meter h z p (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.meter h x p (t + u.shift a) + s*L.meter h y p (t + u.shift b) := by
  apply L.convex ((hx.stage _).legit _) ((hy.stage _).legit _) ((hz.stage _).legit _) hs
  · apply m.add
    apply Mix.pull
    simp only [map_add, manifest_shift]
    exact Mix.add (.refl _) (mix_shift_same ..)
  · apply Tape.Mix.pull
    simp only [map_add]
    exact Tape.Mix.add (.refl _) (tape_mix ..)

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
