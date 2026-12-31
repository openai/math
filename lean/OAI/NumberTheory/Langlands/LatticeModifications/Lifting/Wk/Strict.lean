module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Kernel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wk.Rotate
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Abelian structure via evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Wk.Strict

open ActionA

variable {A D : Ac.{0}} [Tensor A]
variable {T : ActionA D A}
variable {F G : Strict T}

theorem ext {t u : Mor F G} (h : app t (tUnit A) = app u (tUnit A)) : t = u :=
  Wk.ext fun a => (fromUnit F a).hom_isIso.cancel_left.mp (by
    rw [← fromUnit_over, ← fromUnit_over, h])

theorem isIso (t : Mor F G) (h : (app t (tUnit A)).IsIso) : t.IsIso := by
  have ht (a) : (app t a).IsIso := by
    refine Mor.IsIso.of_seq_right ?_ (fromUnit F a).hom_isIso
    rw [← fromUnit_over]
    exact ((T.right a).map_isIso h).seq (fromUnit G a).hom_isIso
  exact (Wk.iso (fun a => (ht a).iso) (nat t) (over t)).hom_isIso

variable [Abel D]

def model (T : ActionA D A) : ModelA.{0,0} (Strict T) where
  El F := El (af F (tUnit A))
  act t := (app t (tUnit A)).addHom
  act_aid := Mor.aid_apply
  act_seq _ _ := Mor.seq_apply _ _
  act_add _ _ := Mor.add_apply _ _

@[instance_reducible]
def abel (h : Flat T) : Abel (Strict T) where
  model := model T
  good := {
    faithful := fun _ _ e => ext (Mor.ext e)
    hasKer := fun t =>
      let K := Ker.std t
      ⟨_, K.incl h, (K.atX (tUnit A)).mono, (K.atX (tUnit A)).ker⟩
    hasCoker := fun t =>
      let Q := Coker.std t
      ⟨_, Q.proj h, (Q.atX (tUnit A)).epi, (Q.atX (tUnit A)).coker⟩
    reflects := fun t e => isIso t (Mor.isIso_iff.mpr e)
  }

theorem evalExact (h : Flat T) :
    letI := abel h
    (eval (T := T) (S := regular A) (tUnit A)).Exact :=
  letI := abel h
  fun _ _ _ _ _ e => ⟨e.monic, e.exact, e.epic⟩

@[instance_reducible]
def measured [Measured D] (h : Flat T) :
    letI := abel h
    Measured (Strict T) :=
  letI := abel h
  { len := {
      toFun := fun X => len D (af X (tUnit A))
      zero := (len D).zero
      add := fun e => (len D).add (evalExact h e)
      nonneg := fun _ => (len D).nonneg _
    }
    faithful := fun _ e => ext (len_faithful D _ e) }

end Wk.Strict
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
