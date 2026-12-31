module

public import OAI.NumberTheory.Langlands.WireSys.Cone
public import OAI.NumberTheory.Langlands.Law.Realizable
import OAI.NumberTheory.Langlands.Law.Closed

/-!
# Tick: law intrinsically on all wire cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac

open Law

variable {N : Ac.{0}} [Tensor N] (S : WireSys N)

/-- Map being ranked, extended to the ambient wire. -/
def strike (t : Test S.cone N) :
    Mor (S.coneForget t.left.src ⊗ₒ t.right.src) (S.coneForget t.left.tgt ⊗ₒ t.right.tgt) :=
  Fmt.pair (tensorBi N) (t.left.map S.coneForget) t.right

/-- Value on a cut port: rank of image after cylinder. -/
def tick : TLaw S.cone N :=
  fun t => rk (S.map (S.strike t) (S.ten.cyl t.right.src t.left.src.2))

variable {T : WireSys N}

theorem tick_pull (σ : S.Spec T) (t : Test S.cone N) :
    T.tick.pull σ.cone t =
      rk (T.map (S.strike t) (σ.sp (S.ten.cyl t.right.src t.left.src.2))) := by
  erw [σ.sp_cyl]
  rfl

variable [Abel N] [Measured N]

/-- Realizability of the intrinsic incidence law. -/
def Audible : Prop := Realizable S.tick

variable {S}

theorem Audible.reflect (h : T.Audible) (i : S.Emb T) : S.Audible := by
  have e : S.tick = T.tick.pull i.spec.cone := by
    funext t
    rw [tick_pull, Emb.spec_sp, ← i.app_map, i.rk_app]
    rfl
  unfold Audible
  rw [e]
  exact Realizable.pull h _

end OAI.NumberTheory.Langlands.WireSys
