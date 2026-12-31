module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Emboss
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive

/-!
# Coin supply for the keystone

In the unary criterion there are enough coin stamps for zero fees.
This handles recoil and simultaneous rank switches. Also isolate
how paid columns are converted to switches through the vacancy test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D ι : Type} {M : Machine I}

def Pulse.IssuedAt {Y} (g : Pulse M Y) (U : UFrame I) (r : Region M) :=
  ∀ᶠ i in U.f, ∀ a, (M.bench i).s.Supports (r i) (g i a)

theorem Pulse.IssuedAt.uses {Y} {g : Pulse M Y} {U : UFrame I} {r : Region M}
    (h : Pulse.IssuedAt g U r) :
    (Pulse.shot g).Uses U r := by
  filter_upwards [h] with i hi
  intro a k l
  change Guard.ofRegion r |>.accepts i _
  unfold Mat.at MX.val Pulse.shot
  apply Guard.accepts_regrade
  exact Stored.Supports.seq (hi a) ((M.bench i).s.supports_passive ..)

variable [AddCommGroup D] {e : Edict M D ι} {o : Office M D}

theorem Keystone.switch (k : Keystone e o) {Y} (g : Pulse M Y) {w}
    (t : e.TermOK ⟨Y,w⟩) (b : w.WhiteBlank)
    (u : (Pulse.shot g).Uses e.st.U e.region)
    (v : Vacant e.st o.lamp (Pulse.coin g o.toViewer)) : e.Switch w g := by
  have f : FreePulse e.st w Y :=
    ⟨t.toWordTag, b, { t.usage with roles := .of_forall fun _ _ _ => Set.mem_univ _ }⟩
  refine ⟨fun q h => k.basis.motion _ _ (Blank.pulse g q f v h),u,?_⟩
  change e.guard.OK _ _
  rw [k.guard]
  exact Guard.ok_any _

omit [AddCommGroup D] in
theorem WordTag.approaches_word {s : Station I} {Y w}
    (t : WordTag s Y (w : Entry I D)) :
    Approaches s.U s.F (fun i => (Y i).width) w.width where
  supports := t.approaches.supports
  current := by
    filter_upwards [t.width,t.approaches.current] with i e h
    rwa [e]
  le := by
    filter_upwards [t.width,t.approaches.le] with i e h
    rwa [e]
  tendsto := t.approaches.tendsto.congr' (t.width.mono fun _ h => h.symm)

theorem Keystone.coiner (k : Keystone e o) : e.Coiner := by
  intro r h m w b
  let z i := e.region i \ r i
  let f (i : I) (Y : Tokens) := Classical.epsilon fun g =>
    Mint M i Y g ∧ (M.bench i).s.Supports (z i) g
  refine ⟨fun i Y _ => f i Y, fun Y t _ g eg => ?_⟩
  have hf : ∀ᶠ i in e.st.U.f, ∀ a,
      Mint M i _ (g i a) ∧ (M.bench i).s.Supports (z i) (g i a) := by
    filter_upwards [eg,h,k.basic.bank] with i eq sm bank
    intro a
    rw [eq]
    exact Classical.epsilon_spec
      (mint_bank (k.aboard.furnished i).supply (bank.sdiff sm) (Y i))
  have u : Pulse.IssuedAt g e.st.U z := hf.mono fun _ f a => (f a).2
  refine ⟨k.switch g t b (u.uses.mono (.of_forall fun _ => sdiff_le)) ?_,
    u.uses.mono (.of_forall fun _ => by simp [z,sdiff_eq])⟩
  apply k.aboard.toFoundation.vacant t.usage.toAllowed
  · rw [← b.1]
    exact t.toWordTag.approaches_word
  · exact hf.mono fun _ f => (f _).1

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
