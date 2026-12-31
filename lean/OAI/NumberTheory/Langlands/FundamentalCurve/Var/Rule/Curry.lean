module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine.Split
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Currying at extra pins

Natural rules at m+c with coefficient E are equivalent to natural
rules at m with coefficient (cash c)⊗E. This implements moving
designated pins between state interface and coefficient.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N]
variable {P : Palette N}
variable {m n d : Machine P} {A : Shape}
variable {E F G : N}

namespace Rule

open Machine

theorem Natural.point {T : Rule m E} (ht : T.Natural) (i : m.Emb n)
    (u : n.Iso d) (j : m.Emb d) (h : i.trans u.emb = j) :
    (u.coh.hom ▷ₐ E).push (T n i) = T d j := by
  subst j; exact ht ..

theorem Natural.curry {c : Loom P m.A} {T : Rule (m.take c) E} (ht : T.Natural) :
    (curry c T).Natural := by
  intro n d i u
  unfold Rule.curry
  erw [← ht.point _ _ _ (u.add_align i c), ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  rw [u.add_coh]
  unfold hatch Machine.onTake
  strings!

/-- Pack the named payouts into the state via a splitting. -/
def pack (c : Loom P m.A) (i : m.Emb n)
    (u : (n.take (shiftL i.a c)).Iso d) (E : N) :
    IsoA (n.amb ⊗ₒ cash c ⊗ₒ E) (d.amb ⊗ₒ E) :=
  (hatch n (shiftL i.a c) _).symm.trans (u.coh.tensor (.refl _))

theorem Natural.pack_eq {c : Loom P m.A} {T : Rule (m.take c) E} (ht : T.Natural)
    (i : m.Emb n) (u : (n.take (shiftL i.a c)).Iso d) :
    (pack c i u E).hom.push (Rule.curry c T n i) = T _ ((i.add c).trans u.emb) := by
  unfold pack Rule.curry
  rw [← Mor.seq_push, ← ht]
  apply congrArg (fun f => Mor.push f _)
  unfold hatch Machine.onTake
  strings!

variable (c : Loom P m.A) {l : Machine P}

private theorem compatible {T : Rule m (cash c ⊗ₒ E)} (ht : T.Natural)
    (i : m.Emb n) (j : m.Emb d)
    (u : (n.take (shiftL i.a c)).Iso l)
    (v : (d.take (shiftL j.a c)).Iso l)
    (h : (i.add c).trans u.emb = (j.add c).trans v.emb) :
    (pack c i u E).hom.push (T _ i) = (pack c j v E).hom.push (T _ j) := by
  obtain ⟨w, hw, he⟩ := (u.trans v.symm).lift c i j (by
    change ((i.add c).trans u.emb).trans v.symm.emb = _
    rw [h]
    change (j.add c).trans (v.trans v.symm).emb = _
    rw [v.trans_symm]
    rfl)
  have eq : u.coh = (u.trans v.symm).coh.trans v.coh := by
    rw [← Iso.trans_coh]
    change _ = (u.trans (v.symm.trans v)).coh
    rw [v.symm_trans]
    rfl
  rw [← ht.point _ _ _ hw, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold pack hatch
  rw [eq, he]
  unfold Machine.onTake
  strings!

private theorem find {T : Rule m (cash c ⊗ₒ E)} (ht : T.Natural)
    (j : (m.take c).Emb d) :
    ∃ V, ∀ {n} (i : m.Emb n) (u : (n.take (shiftL i.a c)).Iso d),
      (i.add c).trans u.emb = j → (pack c i u E).hom.push (T _ i) = V := by
  obtain ⟨b, p, s, hs⟩ := j.split c
  exact ⟨_, fun i u h => compatible c ht i p u (.pins s) (h.trans hs.symm)⟩

theorem exists_curry {T : Rule m (cash c ⊗ₒ E)} (ht : T.Natural) :
    ∃ U : Rule (m.take c) E, U.Natural ∧ curry c U = T := by
  let U : Rule (m.take c) E := fun _ j => (find c ht j).choose
  have hu {n d} (i : m.Emb n) (u : (n.take (shiftL i.a c)).Iso d) :
      (pack c i u E).hom.push (T _ i) = U _ ((i.add c).trans u.emb) :=
    (find c ht _).choose_spec i u rfl
  refine ⟨U, ?_, ?_⟩
  · intro d l j v
    obtain ⟨b, i, s, rfl⟩ := j.split c
    rw [← hu i, ← Mor.seq_push]
    refine Eq.trans ?_ (hu i ((Iso.pins s).trans v))
    apply congrArg (fun f => Mor.push f _)
    unfold pack
    rw [Iso.trans_coh]
    strings!
  · funext n i
    unfold curry
    erw [← hu i (.refl _), ← Mor.seq_push]
    refine Eq.trans ?_ (Mor.aid_push _)
    apply congrArg (fun f => Mor.push f _)
    unfold pack
    rw [Iso.refl_coh]
    unfold hatch Machine.onTake
    strings!

theorem curry_le_iff {T U : Rule (m.take c) E} (ht : T.Natural) (hu : U.Natural) :
    curry c T ≤ curry c U ↔ T ≤ U := by
  refine ⟨fun h d j => ?_, fun h n i => Mor.push_mono _ (h _ _)⟩
  obtain ⟨b, i, s, rfl⟩ := j.split c
  rw [← ht.pack_eq, ← hu.pack_eq]
  exact Mor.push_mono _ (h ..)

end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

