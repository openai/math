module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vox.Panel
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vox.Fibre

/-!
# Literal auxiliary arena

Feed values in the full ring R to Vox valuations in the panel.
Every frame is admitted.

The kernel test ("win") here is existential witness. Patching
witnesses and imposing sector type are possible by SAT and disjointness
at a capturing probe. Thus obtain all the rules of the energy arena.

As we only run the tank at one chosen precision, the last lemma
handles comparison against calculated kernels one narrow strip
at a time; no claim is needed on broad kernels themselves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open MT Analysis.Langlands.Square EN AddGroup Vox
open scoped Echo.Console

variable {B : Bank} {R A : Type} [CommRing R] [AddCommGroup A] [FG A]

namespace MT.Model

/-- Win the kernel test, by witness (at floor zero). -/
def Wins (m : Model B) (P : Vox B.geo R) (x : R) (u : Signals R) : Prop :=
  ∃ v : Signals R, m.FloorTap v ∧ m.Hears P (u + broadcast x * v)

variable [Echo.Console B] {m : Model B}
variable {P Q : Vox B.geo R} {u v : Signals R} {x : R}

lemma Hears.wins (h : m.Hears P u) (x : R) : m.Wins P x u :=
  ⟨0, (hears_zero m P).low, by simpa⟩

lemma wins_zero : m.Wins P 0 u ↔ m.Hears P u := by
  refine ⟨?_, (·.wins 0)⟩
  rintro ⟨_,_,k⟩
  simpa using k

lemma Wins.mono (h : m.Wins P x u) (le : Q ≤ P) : m.Wins Q x u :=
  let ⟨_,t,k⟩ := h; ⟨_,t,k.mono le⟩

lemma wins_trivial (t : m.FloorTap u) : m.Wins P x (broadcast x * u) :=
  ⟨-u, t.map (-·), by rw [mul_neg, add_neg_cancel]; apply hears_zero⟩

lemma hears_act (t : m.FloorTap u) (x : R) :
    m.Hears P (broadcast x * u) ↔ m.Hears (x • P) u :=
  (hears_pull t (.mulLeft x)).symm

lemma Wins.scalar (h : m.Wins P x u) (st : P.Stable) (r : R) :
    m.Wins P x (broadcast r * u) := by
  obtain ⟨v,t,k⟩ := h
  refine ⟨broadcast r * v, t.map (r * ·), ?_⟩
  rw [mul_left_comm, ← mul_add]
  exact (hears_act k.low r).mpr (k.mono (st r))

lemma Wins.sub (h : m.Wins P x u) (h' : m.Wins P x v) : m.Wins P x (u-v) := by
  obtain ⟨a,t,k⟩ := h
  obtain ⟨b,s,l⟩ := h'
  refine ⟨a-b,(t.pair s (.const _)).map (fun z => z.1 - z.2), ?_⟩
  rw [mul_sub, sub_add_sub_comm]
  exact k.sub l

def winGroup (m : Model B) (P : Vox B.geo R) (x : R) : AddSubgroup (Signals R) :=
  .ofSub (m.Wins P x) ⟨_,(hears_zero m P).wins x⟩
    (fun _ a _ b => by rw [← sub_eq_add_neg]; exact Wins.sub a b)

lemma Wins.patch (h : m.Wins P x u) (h' : m.Wins Q x u)
    (p : P.Stable) (q : Q.Stable) {j : A →+ R} (s : (P ⊔ Q).Seen j)
    (d : Disjoint (P.run j) (Q.run j)) : m.Wins (P ⊔ Q) x u := by
  obtain ⟨a,ta,ka⟩ := h
  obtain ⟨b,tb,kb⟩ := h'
  obtain ⟨v,t,hv,kv⟩ := hears_glue ta tb s d
  refine ⟨v,t,Hears.sup ?_ ?_⟩
  · have r := ka.add ((hears_act hv.low x).mpr (hv.mono (p x)))
    rwa [add_assoc, mul_sub, add_sub_cancel] at r
  · have r := kb.add ((hears_act kv.low x).mpr (kv.mono (q x)))
    rwa [add_assoc, mul_sub, add_sub_cancel] at r

lemma Wins.typed {s : Cut} {t : ℝ} (h : m.Wins P x u) (p : P.Stable)
    (l : Lit B P s t) (hs : Region s) :
    ∃ v, m.TypeOn s v ∧ m.Hears P (u - broadcast x * v) := by
  obtain ⟨a,ta,ka⟩ := h
  obtain ⟨v,t,k⟩ := hears_type ta l hs
  refine ⟨-v, t.map (-·), ?_⟩
  have r := ka.sub ((hears_act k.low x).mpr (k.mono (p x)))
  rw [mul_neg, sub_neg_eq_add]
  rwa [mul_sub, add_sub_assoc, sub_sub_cancel] at r

lemma Wins.killed (h : m.Wins P x u) (le : Q ≤ P) (k : x • Q = ⊥) :
    m.Hears Q u := by
  obtain ⟨v,t,r⟩ := h
  have s : m.Hears Q (broadcast x * v) := by rwa [hears_act t,k,hears_bot]
  simpa using (r.mono le).sub s

open AddMonoidHom

lemma wins_iff {j : A →+ R} (s : P.Seen j)
    (le : Q ≤ P) (k : x • Q = ⊥)
    (len : P.size j - (x • P).size j ≤ Q.size j)
    {u : Ω → A} (t : m.FloorTap u) :
    m.Wins P x (j ∘ u) ↔ m.Ear (Q.run j) u := by
  refine ⟨fun h => (hears_run t j).mp (h.killed le k), fun e => ?_⟩
  let i := (mulLeft x).comp j
  let c := j.coprod i
  have l : (Q.run j).pull (fst ..) ≤ P.run c := by
    have h := Q.run_sub c (i.comp (snd A A))
    have f : c - i.comp (snd A A) = j.comp (fst ..) := by ext; simp [c]
    have b : Q.run i = ⊥ := by change (x • Q).run j = _; rw [k, run_bot]
    rw [f, Q.comp, Q.comp i, b, Echo.pull_bot, sup_bot_eq] at h
    exact h.trans (le c)
  have size : (P.run c).len ≤ (Q.run j).len + ((P.run c).pull (inr ..)).len := by
    rw [P.right]
    exact (s c).trans (sub_le_iff_le_add.mp len)
  obtain ⟨v,r⟩ := Echo.Console.complete _ _ l size e
  refine ⟨j ∘ v,r.low.map (j ∘ Prod.snd), ?_⟩
  exact (hears_run r.low c).mpr r

lemma wins_fibre {j : A →+ R} {W} {p} (r : Reservoir (G := B.geo) j p W)
    (cx : Clef p W x) {n} (le : fibre W x ≤ W n)
    {u : Ω → A} (t : m.FloorTap u) :
    m.Wins (W n) x (j ∘ u) ↔ m.Ear ((fibre W x).run j) u :=
  wins_iff (r.seen _) le (r.killed cx) (r.loss_eq cx ⟨_,le_rfl⟩ le).le t

end MT.Model

variable [Echo.Console B]

namespace Vox.Panel

open MT.Model
variable {F : Image → Vox B.geo R} {d : ℝ}

lemma witness (p : Panel B F d) {m : Model B} {s : Cut} (hs : Region s)
    {f} (hf : Frame f) {x : R} {u} (hu : m.TypeOn s u)
    (h : m.Wins (F f) x u) :
    ∃ v, m.TypeOn s v ∧ m.Hears (F f) (u - broadcast x * v) := by
  obtain ⟨t,ht,k⟩ := top hf
  let S := (Prod.fst : Xi → _) ⁻¹' s
  have ms : MeasurableSet S := measurable_fst hs.meas
  rw [p.split hf ms] at h ⊢
  have l := p.lit (hf.indicator ms) hs.meas ht (by
    filter_upwards [k] with y hy
    by_cases mem : y.1 ∈ s <;> simp [patch,S,mem,hy])
  have l' := p.lit (hf.indicator ms.compl) hs.meas.compl ht (by
    filter_upwards [k] with y hy
    by_cases mem : y.1 ∈ s <;> simp [patch,S,mem,hy])
  obtain ⟨v,t,a⟩ := (h.mono le_sup_left).typed (p.stable (hf.indicator ms)) l hs
  exact ⟨v,t,a.sup (((hu.pair t hs).map (fun z => z.1 - x*z.2)).hears l')⟩

/-- Literal arena. -/
def tank (p : Panel B F d) (m : Model B) : Arena m R where
  adm := Frame
  win x g := m.winGroup (F g) x
  admits_zero := frame_zero
  frame h := h
  smaller _ h _ := h
  scalar hf r _ h := Wins.scalar h (p.stable hf) r
  tap hf hs ht le h := (hears_patch h (p.lit hf hs ht le)).wins 0
  easier x _ _ h := (wins_zero.mp h).wins x
  trivial _ _ _ h := wins_trivial h
  mono hf hg le _ h := Wins.mono h (p.mono hf hg le)
  patching x hf S hs u h := by
    obtain ⟨_,_,_,_,s⟩ := (p.scale hf).exists_seen
    have d := p.split_disjoint hf hs s
    rw [p.split hf hs] at s ⊢
    exact Wins.patch h.1 h.2 (p.stable (hf.indicator hs)) (p.stable (hf.indicator hs.compl)) s d
  witness hf hs hu h := by
    obtain ⟨_,t,a⟩ := p.witness hs.region hf hu h; exact ⟨_,t,a.wins 0⟩
  energy hf hg hh _ _ c _ _ hu hv h k :=
    (p.charge hf hg hh c hu hv (wins_zero.mp h) (wins_zero.mp k)).wins 0

lemma mem_tank (p : Panel B F d) {m : Model B} {x g u} :
    u ∈ (p.tank m).win x g ↔ m.Wins (F g) x u := .rfl

end Vox.Panel
end OAI.NumberTheory.Langlands.WeightMonodromy
