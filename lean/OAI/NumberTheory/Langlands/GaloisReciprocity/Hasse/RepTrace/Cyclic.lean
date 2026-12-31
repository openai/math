module

public import OAI.NumberTheory.Langlands.FRep.CyclicTrace
import OAI.NumberTheory.Langlands.FRep.Indecomp

/-!
# Cyclic traces as tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse


open FRep

structure RepTrace (K G : Type) [Field K] [Group G] where
  val : ∀ X : FRep K G, X.Hom X → K
  cyclic : CyclicTrace val

namespace RepTrace

variable {K G H : Type} [Field K] [Group G] [Group H]
variable {X Y : FRep K G}

def weight (T : RepTrace K G) (X : FRep K G) := T.val X (.id _)

def character (K : Type) [Field K] (g : G) : RepTrace K G :=
  ⟨_, cyclicTrace_char K g⟩

def pull (T : RepTrace K H) (f : H →* G) : RepTrace K G where
  val X u := T.val (X.comp f) (u.restrict f)
  cyclic := {
    add := fun _ a b => T.cyclic.add _ (a.restrict _) (b.restrict _)
    smul := fun _ c a => T.cyclic.smul _ c (a.restrict _)
    comp := fun a b => T.cyclic.comp (a.restrict _) (b.restrict _) }


def post (U : FRep K G) (u : X.Hom Y) : U.Hom X →ₗ[K] U.Hom Y where
  toFun v := u.comp v
  map_add' _ _ := DFunLike.ext _ _ fun _ => map_add u _ _
  map_smul' _ _ := DFunLike.ext _ _ fun _ => map_smul u _ _

def probe (U : FRep K G) : RepTrace K G where
  val _ u := LinearMap.trace K _ (post U u)
  cyclic := {
    add := fun _ a b => map_add (LinearMap.trace K _) (post U a) (post U b)
    smul := fun _ c a => map_smul (LinearMap.trace K _) c (post U a)
    comp := fun a b => LinearMap.trace_comp_comm' (post U a) (post U b) }

lemma probe_weight (U : FRep K G) (X : FRep K G) :
    (probe U).weight X = (U.homDim X : K) :=
  LinearMap.trace_id K (U.Hom X)

lemma iso_of [CharZero K] (h : ∀ T : RepTrace K G, T.weight X = T.weight Y) : X.Iso Y :=
  iso_of_homDim (fun U => by
    have := h (probe U)
    rw [probe_weight,probe_weight] at this
    exact_mod_cast this)


open Function
variable (T : RepTrace K G)

lemma zero (X : FRep K G) : T.val X 0 = 0 := by
  simpa using T.cyclic.smul X 0 0

lemma of_injective (i : X.Hom Y) (inj : Injective i)
    {a : X.Hom X} {b : Y.Hom Y}
    (comm : ∀ x, i (a x) = b (i x))
    (hit : ∀ y, ∃ x, i x = b y) : T.val X a = T.val Y b := by
  choose r hr using hit
  let l : Y.Hom X := Hom.mk' _ _
    { toFun := r
      map_add' := fun _ _ => inj (by rw [hr,map_add,map_add,hr,hr])
      map_smul' := fun _ _ => inj (by dsimp; rw [hr,map_smul,map_smul,hr]) }
    (fun g y => inj (by change i (r _) = i (X.ρ g (r _)); rw [hr,i.comm,hr,b.comm]))
  have e : l.comp i = a :=
    DFunLike.ext _ _ (fun x => inj ((hr _).trans (comm x).symm))
  rw [←e,T.cyclic.comp,show i.comp l = b from DFunLike.ext _ _ hr]

lemma of_equiv (e : X ≃ₗ[K] Y)
    (he : ∀ g x, e (X.ρ g x) = Y.ρ g (e x))
    {a : X.Hom X} {b : Y.Hom Y}
    (comm : ∀ x, e (a x) = b (e x)) :
    T.val X a = T.val Y b :=
  T.of_injective (Hom.mk' _ _ e.toLinearMap he) e.injective comm
    (fun _ => e.surjective _)


lemma split {I : Type} [Fintype I] (Y : I → FRep K G) (p : ∀ i, X.Hom (Y i))
    (hp : Bijective fun x => (fun i => p i x))
    (u : X.Hom X) (v : ∀ i, (Y i).Hom (Y i))
    (comm : ∀ i x, (∀ j, j ≠ i → p j x = 0) → p i (u x) = v i (p i x)) :
    T.val X u = ∑ i, T.val (Y i) (v i) := by
  classical
  let e := ((X.homPi Y).symm p).ofBijective hp
  let r (i) := e.symm.toIntertwiningMap.comp (FRep.single Y i)
  have coord (i j y) : p j (r i y) = FRep.single Y i y j :=
    congrFun (e.apply_symm_apply _) j
  have back (x) : ∑ i, r i (p i x) = x := by
    apply hp.injective
    funext j
    change p j _ = p j _
    rw [map_sum, Finset.sum_eq_single j]
    · simp [coord]
    · intro i _ hij; simp [coord,hij.symm]
    · simp
  rw [T.cyclic.through _ _ Y (fun i => (p i).comp u) r (fun x => back (u x))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  refine DFunLike.ext _ _ fun y => ?_
  change p i (u (r i y)) = _
  rw [comm]
  · simp [coord]
  · intro j h; simp [coord,h]

end RepTrace
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
