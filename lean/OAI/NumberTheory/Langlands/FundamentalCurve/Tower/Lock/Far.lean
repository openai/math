module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
public import OAI.NumberTheory.Langlands.WireSys.FlagSpec
import OAI.NumberTheory.Langlands.WireSys.FlagLift
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed

/-!
# Diagonal layer on a pair, and near and far flag coverage

Let R be another lock (intended as coarser level). The Far wire lives
in the fine product, but is fixed by the diagonal action of R.H.
Thus it captures any flag known to be at the fine level *and*
diagonally fixed (and of course unary R flags at either axis).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

open WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L R : T.Lock)
  {X : B.R.N}

/-- Diagonal layer as a subwire of the pair. -/
def farSub : (L.prod (Option Unit)).Sub :=
  (L.action _).fix ((fun k _ => (1, k)) '' (R.H : Set T.K))

abbrev FarWire := (L.farSub R).sys

def farEmb : (L.FarWire R).Emb (L.prod (Option Unit)) := (L.farSub R).incl

lemma mem_farSub {x : (L.prod (Option Unit)).pred X} :
    (L.farSub R).mem x ↔ ∀ k ∈ R.H, L.act (fun _ => (1, k)) x = x := by
  simp only [farSub, RightAct.mem_fix, Set.mem_image, forall_exists_index, and_imp,
    SetLike.mem_coe]
  exact ⟨fun h k hk => h _ k hk rfl, by rintro h _ k hk rfl; exact h k hk⟩

lemma far_fixed (x : (L.FarWire R).pred X) {k : T.K} (hk : k ∈ R.H) :
    L.act (fun _ => (1, k)) (L.farEmb R x) = L.farEmb R x :=
  (L.mem_farSub R).mp x.property k hk

/-- The near inclusion (coarse unary into fine unary). -/
def nearEmb (hle : L.H ≤ R.H) : R.unary.Emb L.unary :=
  Sub.inclusion (T.atLevel_anti hle)

lemma incl_near (hle : L.H ≤ R.H) (x : R.unary.pred X) :
    L.unarySub.incl (L.nearEmb R hle x) = R.unarySub.incl x := rfl

lemma near_fixed (hle : L.H ≤ R.H) (x : R.unary.pred X) {k : T.K} (hk : k ∈ R.H) :
    L.shift (1, k) (L.nearEmb R hle x) = L.nearEmb R hle x :=
  L.unarySub.incl.injective (R.mem_unarySub.mp x.property k hk)

variable [T.ProductLaws]

instance : (L.FarWire R).Attained := by
  apply Sub.AttainClosed.attained
  exact RightAct.attainClosed_fix ..

lemma cover_near (hle : L.H ≤ R.H)
    (x : L.unary.Flag X) (hx : ∀ k ∈ R.H, (L.shift (1, k)).flag x = x) :
    ∃ z, (L.nearEmb R hle).flag z = x := by
  apply Emb.exists_flag_eq
  refine fun r _ => ⟨⟨L.unarySub.incl (x.ge r), R.mem_unarySub.mpr fun k hk => ?_⟩, rfl⟩
  rw [← incl_shift, ← Emb.ge_flag, hx k hk]

lemma cover_far (x : (L.prod (Option Unit)).Flag X)
    (hx : ∀ k ∈ R.H, (L.act (fun _ => (1, k))).flag x = x) :
    ∃ z, (L.farEmb R).flag z = x := by
  apply Emb.exists_flag_eq
  refine fun r _ => ⟨⟨_, (L.mem_farSub R).mpr fun k hk => ?_⟩, rfl⟩
  rw [← Emb.ge_flag, hx k hk]

lemma cover_far_axis (j : Option Unit) (x : L.unary.Flag X)
    (hx : ∀ k ∈ R.H, (L.shift (1, k)).flag x = x) :
    ∃ z, (L.farEmb R).flag z = (L.axis j).flag x := by
  refine L.cover_far R _ fun k hk => flag_ext_ne fun r _ => ?_
  rw [Emb.ge_flag, Emb.ge_flag, L.act_axis, ← Emb.ge_flag, hx k hk]

/-- Lifting coarse cuts along either leg. -/
def farAxis (hle : L.H ≤ R.H) (j : Option Unit) : R.unary.Emb (L.FarWire R) :=
  (L.farSub R).lift ((L.axis j).comp (L.nearEmb R hle))
    fun x => (L.mem_farSub R).mpr fun k hk => by
      rw [Emb.comp_app, L.act_axis, L.near_fixed R hle x hk]

lemma farEmb_farAxis (hle : L.H ≤ R.H) (j : Option Unit) (x : R.unary.pred X) :
    L.farEmb R (L.farAxis R hle j x) = L.axis j (L.nearEmb R hle x) := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
