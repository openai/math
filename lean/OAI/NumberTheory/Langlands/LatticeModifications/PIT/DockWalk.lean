module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock.DockAxis

/-!
# Dock: pulling back walks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock

open scoped Ac
open Filter
open Supply
open scoped Topology

open Cube

variable [Serre.Available.{0}] {I J : Type} {s : Station I} {t : Station J}
  {M : Machine I} {N : Machine J} {b : s.U.Branch t.U}
  {p : Lamps M} {q : Lamps N} {d : Dock s t b p q}

section
variable {x : Qty} {n : ℕ} {Y : Fin n → I → Tokens}
  {P Q : Vtx n → Plate p} {P' Q' : Vtx n → Plate q}
  {E : Battery M} {E' : Battery N}
  {f : ∀ a, StepOp (Y a) E} {g : ∀ a, StepOp (Y a ∘ b.base) E'}

private def loss (P Q : Vtx n → Plate q) (j : J) {X : N.N j} {W : Fin n → Tokens}
    (g : ∀ a, Mor X (N.V j (W a) ⊗ₒ X)) (D : Vtx n → Tokens) :=
  gap _ (fun s t e => edgeMap (q := q) j (g e.step.choose) (D s) (D t))
    (fun s => (P s).wr j (D s) X) (fun s => (Q s).wr j (D s) X)

omit [Serre.Available] in
private lemma congrLoss {j} {X Z : N.N j} {W : Fin n → Tokens}
    {g : ∀ a, Mor X (N.V j (W a) ⊗ₒ X)}
    {h : ∀ a, Mor Z (N.V j (W a) ⊗ₒ Z)} (x : X = Z) (gh : ∀ a, HEq (g a) (h a)) (D) (k) :
    loss P' Q' j g D k = loss P' Q' j h D k := by
  subst Z
  rw [show g = h from funext fun a => eq_of_heq (gh a)]

lemma lossLimit (h : d.Safe) (r : d.Signs f g)
    (cp : ∀ v, d.Rows (P v) (P' v)) (cq : ∀ v, d.Rows (Q v) (Q' v))
    (D : I → Vtx n → Tokens) (c : ∀ v, Eligible s (fun i => D i v)) (k) :
    ∀ᶠ i in s.U.f, Tendsto (fun j => (q j).ν (tooth g P' Q' j (D (b.base j)) k)) (b.over i).f
      (𝓝 ((p i).ν (tooth f P Q i (D i) k))) := by
  filter_upwards [h.good, r, h.oldLamp, b.eventually_iff.mp h.newLamp,
    eventually_all.mpr (fun v => (cp v).applies (c v)),
    eventually_all.mpr (fun v => (cq v).applies (c v))] with i hi ri old new pc qc
  obtain ⟨T, v, u, hv, ku⟩ := ri hi
  have hν : Tendsto (fun j => (q j).ν (tooth u P' Q' j (D i) k)) (b.over i).f
      (𝓝 ((p i).ν (tooth f P Q i (D i) k))) := by
    apply Lamp.νLimit (d.lens i hi) old new
    refine Heart.Clasp.gapLimit ?_ (fun a => (pc a hi).wr v)
      (fun a => (qc a hi).wr v) (d.lens i hi).scales k
    exact fun a b e => spin (hv e.step.choose) _ _
  apply hν.congr'
  filter_upwards [b.back i, ku] with j ji hj
  subst i
  exact congrArg (q j).ν (congrLoss hj.1 hj.2 _ k)

omit [Serre.Available] in
lemma Eligible.biUnion (y : ∀ a, Eligible s (Y a)) (u : Finset (Fin n)) :
    Eligible s (fun i => u.biUnion (fun a => Y a i)) := by
  induction u using Finset.induction with
  | empty =>
    simp only [Finset.biUnion_empty]
    exact ⟨⟨.of_forall fun i => Finset.empty_subset _, .of_forall fun i => by simp [Tokens.Fits]⟩,
      .of_forall fun i => by simp [Tokens.Plain]⟩
  | insert a u _ ih =>
    simp only [Finset.biUnion_insert]
    exact (y a).union ih

lemma Safe.ks (h : d.Safe) (r : d.Signs f g)
    (y : ∀ a, Allowed s.U s.K s.F (Y a)) (py : ∀ a, ∀ᶠ i in s.U.f, (Y a i).Plain)
    (cp : ∀ v, d.Rows (P v) (P' v)) (cq : ∀ v, d.Rows (Q v) (Q' v))
    (fee : OrdKS t x P' Q' g) : OrdKS s x P Q f := by
  intro A m w hz k
  have c : Eligible s A := ⟨w.allowed, w.plain⟩
  have y' : ∀ a, Eligible s (Y a) := fun a => ⟨y a, py a⟩
  have lim := lossLimit h r cp cq (fun i v => A i ∪ fill Y v i)
    (fun v => c.union (Eligible.biUnion y' _)) k
  have d : Eligible s (full Y) := Eligible.biUnion y' _
  exact h.small w (fee _ _ (h.mark w) (h.fits w d.toAllowed hz) k) lim

lemma Safe.walks {D ι : Type} [AddCommGroup D] {c : Duplex p D} {c' : Duplex q D}
    {a : Heading D ι} {e : D} (h : d.Safe) (v : d.Version c c') (r : d.Signs f g)
    (y : ∀ a, Allowed s.U s.K s.F (Y a)) (fee : WalksFee t c' a x e g) :
    WalksFee s c a x e f := by
  have plain : ∀ j, ∀ᶠ i in s.U.f, (Y j i).Plain :=
    fun j => b.reindex.eventually_iff.mp (fee.plain j)
  exact {
    plain
    raises := by rw [Duplex.Raises, v.zone]; exact fee.raises
    pay w j k := h.pay r (y j) (plain j) (v.cut ..) (v.cut ..) (fee.pay (v.zone ▸ w) j k)
    cube z b w := h.ks r y plain (fun _ => v.cut ..) (fun _ => v.cut ..) (fee.cube z b w) }

end

lemma Safe.rowsTop (h : d.Safe) : d.Rows ⊤ ⊤ := by
  filter_upwards [h.oldLamp, b.eventually_iff.mp h.newLamp] with i hi hq
  intro _ _ _ _ _
  exact (RangePair.top _).row hi.1 (hq.mono fun j hj => hj.1)

lemma Safe.rowsBot (h : d.Safe) : d.Rows ⊥ ⊥ := by
  filter_upwards [h.oldLamp, b.eventually_iff.mp h.newLamp] with i hi hq
  intro _ _ _ _ _
  exact (RangePair.bot _).row hi.1 (hq.mono fun j hj => hj.1)

lemma Safe.walkLaw (h : d.Safe) : d.WalkLaw where
  kerSafe := h
  rowsTop := h.rowsTop
  rowsBot := h.rowsBot
  pay := h.pay
  ks := h.ks
  walks := h.walks

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dock

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

theorem dockLaw [Serre.Available.{0}] : DockLaw :=
  fun _ h => h.walkLaw
