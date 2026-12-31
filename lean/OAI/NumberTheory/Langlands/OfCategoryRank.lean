module

public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.RawPP.Length.PPRank

/-!
# Length on subobject systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u
variable {C D : Ac.{u}} [Abel C]

section

variable {G : Type} [AddCommGroup G] [PartialOrder G]

@[instance_reducible] def Length.toPP (ℓ : Length C G) : (PP.ofCategory C).Length G where
  val := ℓ.sb
  bot := ℓ.sb_bot _
  add := by
    intro X Y f p
    change ℓ.sb p = ℓ.sb (p ⊓ f.pull ⊥) + ℓ.sb (f.push p)
    rw [Mor.pull_bot, add_comm, Length.sb_push_add]

@[instance_reducible] def AF.ppLength (F : AF D C) (ℓ : Length C G) : F.pp.Length G where
  val := ℓ.sb
  bot := ℓ.sb_bot _
  add f p := ℓ.toPP.add (F.map f) p

theorem Length.toPP_rank (ℓ : Length C G) {X Y : C} (f : Mor X Y) :
    ℓ.toPP.rank f = ℓ.rk f := by
  change ℓ.sb (f.push ⊤) = _
  rw [Mor.push_top]
  rfl

theorem AF.ppLength_rank (F : AF D C) (ℓ : Length C G) {X Y : D} (f : Mor X Y) :
    (F.ppLength ℓ).rank f = ℓ.rk (F.map f) :=
  ℓ.toPP_rank (F.map f)

variable [IsOrderedAddMonoid G] (ℓ : Length C G)

theorem Length.toPP_mono : ℓ.toPP.Mono :=
  fun _ _ _ h => ℓ.sb_mono h

theorem Length.toPP_strict (h : ℓ.Faithful) : ℓ.toPP.Strict :=
  fun _ _ _ hp => h.sb_strictMono _ hp

theorem AF.ppLength_mono (F : AF D C) : (F.ppLength ℓ).Mono :=
  fun _ _ _ h => ℓ.sb_mono h

theorem AF.ppLength_strict (F : AF D C) (h : ℓ.Faithful) : (F.ppLength ℓ).Strict :=
  fun _ _ _ hp => h.sb_strictMono _ hp

end

variable [Measured C]

@[instance_reducible] def RankPP.ofCategory (C : Ac) [Abel C] [Measured C] : RankPP C where
  toPP := PP.ofCategory C
  len := (Langlands.len C).toPP
  strict := (Langlands.len C).toPP_strict (len_faithful C)

@[instance_reducible] def AF.rankPP (F : AF D C) : RankPP D where
  toPP := F.pp
  len := F.ppLength (len C)
  strict := F.ppLength_strict _ (len_faithful C)

end OAI.NumberTheory.Langlands
