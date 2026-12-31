module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectPipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Readback

/-!
# Replicating signals

We have room in a battery to process a certain number of delivery
arrows `T → M_i`, but need to cut them down by a small passive wire D.
Here we show how a cut-down signal can be replicated to a signal on T.
The replication is natural, respects kernels and multiplies readback.

This is a key step for maintaining a uniform detection margin; even
though our sensors may be installed on only a small fraction of the total
mass, replication allows all error accounting on the original scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {b : Base S} {s : Format} {x : Station b s} {i : s.Label}
  {T T' D : S} {A : b.cat.ac}

namespace Station

/-- Signal at an individual observation. -/
def Signal (x : Station b s) (i : s.Label) {T : S} {A : b.cat.ac}
    (f : Mor (b.w T) A) (U : Sb (x.wire i ⊗ₒ T)) : Prop :=
  (x.seed.output f i).ker = x.real.sub U

namespace Signal

variable {f : Mor (b.w T) A} {U : Sb (x.wire i ⊗ₒ T)}

lemma pre (good : x.Good) (h : x.Signal i f U) (p : Mor T' T) :
    x.Signal i (b.w.map p ≫ₐ f) ((x.wire i ◁ₐ p).pull U) := by
  have sq : x.real.map (x.wire i ◁ₐ p) ≫ₐ (x.seed.run i T).hom =
      (x.seed.run i T').hom ≫ₐ (x.grid.eval i).map (b.w.map p) :=
    (x.compare i).natural p
  have eq : x.seed.output (b.w.map p ≫ₐ f) i =
      x.real.map (x.wire i ◁ₐ p) ≫ₐ x.seed.output f i := by
    rw [Seed.output, Seed.output, AF.map_seq, ← Mor.seq_assoc _ (x.seed.run i T).hom,
      sq, Mor.seq_assoc]
  unfold Signal at *
  rw [eq, Mor.ker_seq, h, good.scale.exact.sub_pull]

lemma ins (good : x.Good) (w : len S D = 1) :
    x.Signal i ((b.insert D T w).hom ≫ₐ f) (amp D U) ↔ x.Signal i f U := by
  let e := x.move i D T w
  have sq : x.seed.output ((b.insert D T w).hom ≫ₐ f) i =
      e.hom ≫ₐ x.seed.output f i := by
    rw [Seed.output, Seed.output, AF.map_seq]
    change _ = ((x.seed.run i _).hom ≫ₐ _ ≫ₐ (x.seed.run i _).inv) ≫ₐ _
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom_seq]
    rfl
  have ins : e.hom.push (x.real.sub (amp D U)) = x.real.sub U :=
    good.insert i D T w U
  rw [Signal, Signal, sq, Mor.ker_seq]
  constructor
  · intro h
    rw [← ins, ← h, e.hom_epic.push_pull]
  · intro h
    rw [h, ← ins, e.hom_monic.pull_push]

lemma cell [TensorExact S] (good : x.Good) (w : len S D = 1)
    {f : Mor (b.w (tUnit S)) A} {U : Sb (x.wire i)}
    (h : x.Signal i f ((tRUnit _).hom.pull U)) :
    x.Signal i ((b.cell D w).hom ≫ₐ f) ((tRight D).sub U) := by
  rw [cyl_unit] at h
  have hz := pre good ((ins good w).mpr h) (tRUnit D).inv
  rw [cyl_amp, cyl_monic _ (tRUnit D).inv_monic, ← Mor.seq_assoc] at hz
  exact hz

variable {I : Type} [Finite I]

lemma via_proj (good : x.Good)
    {Z : I → b.cat.ac} {F : Mor (b.w T) (bipro Z)} {V : I → Sb (x.wire i ⊗ₒ T)}
    (h : ∀ j, x.Signal i (F ≫ₐ bipro.proj Z j) (V j)) :
    x.Signal i F (meet V) := by
  rw [Signal, sub_meet good.scale.exact]
  refine (biproKer ((x.grid.eval i).mapBipro (biproData Z)) _).trans ?_
  apply congrArg meet
  funext j
  have eq : x.seed.output F i ≫ₐ (x.grid.eval i).map (bipro.proj Z j) =
      x.seed.output (F ≫ₐ bipro.proj Z j) i := by
    rw [Seed.output, Seed.output, AF.map_seq, Mor.seq_assoc]
  exact (congrArg Mor.ker eq).trans (h j)

lemma lift (good : x.Good)
    {Z : I → b.cat.ac} {F : ∀ j, Mor (b.w T) (Z j)} {V : I → Sb (x.wire i ⊗ₒ T)}
    (h : ∀ j, x.Signal i (F j) (V j)) :
    x.Signal i (bipro.lift F) (meet V) :=
  via_proj good fun j => by rw [bipro.lift_proj]; exact h j

end Signal
end Station

variable {n : ℕ}

/-- A passive wire whose n-fold replication can be suppressed. -/
@[instance_reducible] def Thin (D : S) (n : ℕ) : Prop :=
  len S (bipro fun _ : Fin n => D) = 1

namespace Thin

def fan (b : Base S) (D T : S) (n : ℕ) :
    IsoA (b.w ((bipro fun _ : Fin n => D) ⊗ₒ T))
      (bipro (fun _ : Fin n => b.w (D ⊗ₒ T))) :=
  ((tRight T).seq b.w).biproIso _

private lemma fan_proj (b : Base S) (D T : S) (j : Fin n) :
    (fan b D T n).hom ≫ₐ bipro.proj _ j =
      b.w.map (bipro.proj (fun _ => D) j ▷ₐ T) :=
  bipro.lift_proj _ _

/-- Replication of an arrow. -/
def emit (h : Thin D n) (f : Mor (b.w (D ⊗ₒ T)) A) :
    Mor (b.w T) (bipro fun _ : Fin n => A) :=
  (b.insert (bipro fun _ : Fin n => D) T h).inv ≫ₐ
    (fan b D T n).hom ≫ₐ bipro.map (fun _ => f)

variable (h : Thin D n)

private lemma emit_proj (f : Mor (b.w (D ⊗ₒ T)) A) (j : Fin n) :
    (b.insert (bipro fun _ : Fin n => D) T h).hom ≫ₐ h.emit f ≫ₐ bipro.proj _ j =
      b.w.map (bipro.proj (fun _ => D) j ▷ₐ T) ≫ₐ f := by
  rw [emit, Mor.seq_assoc, IsoA.hom_inv_seq, Mor.seq_assoc,
    bipro.map_proj, ← Mor.seq_assoc, fan_proj]

lemma emit_pre (nat : b.Natural) (f : Mor (b.w (D ⊗ₒ T)) A) (p : Mor T' T) :
    b.w.map p ≫ₐ h.emit f = h.emit (b.w.map (D ◁ₐ p) ≫ₐ f) := by
  refine bipro.ext_in fun j => ?_
  have sq := nat (bipro fun _ : Fin n => D) h p
  let e := b.insert (bipro fun _ : Fin n => D) T' h
  apply (show Function.Injective (e.hom ≫ₐ ·) from fun a b t =>
    (e.inv_hom_seq a).symm.trans ((congrArg (e.inv ≫ₐ ·) t).trans (e.inv_hom_seq b)))

  dsimp only [e]
  rw [Mor.seq_assoc (b.w.map p), ← Mor.seq_assoc, sq, Mor.seq_assoc,
    emit_proj, emit_proj, ← Mor.seq_assoc, ← AF.map_seq, wl_seq_wr, ← wr_seq_wl,
    AF.map_seq, Mor.seq_assoc]

lemma emit_signal [TensorExact S] (good : x.Good)
    {f : Mor (b.w (D ⊗ₒ T)) A} {U : Sb (x.wire i ⊗ₒ T)}
    (s : x.Signal i f (amp D U)) :
    x.Signal i (h.emit f) U := by
  apply (Station.Signal.ins good (D := bipro fun _ : Fin n => D) h).mp
  change x.Signal i _ (amp (biproData _).obj U)
  rw [amp_bipro]
  refine Station.Signal.via_proj good fun j => ?_
  erw [Mor.seq_assoc, emit_proj]
  exact Station.Signal.pre good s _

lemma emit_readback (hn : 1 ≤ n) (f : Mor (b.w (D ⊗ₒ T)) A)
    (P : Price b.cat) {χ} (chg : IsCharge χ) :
    readback P χ (h.emit f) = n • readback P χ f := by
  rw [← readback_clone P chg hn]
  apply readback_iso P chg
    ((b.insert _ _ h).symm.trans (fan b D T n)) (.refl _)
  change _ ≫ₐ aid _ = ((b.insert _ _ h).inv ≫ₐ (fan b D T n).hom) ≫ₐ _
  rw [emit, Mor.seq_aid, Mor.seq_assoc]

end Thin
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
