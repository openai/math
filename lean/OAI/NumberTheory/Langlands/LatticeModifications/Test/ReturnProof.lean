module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.ReturnLaw.Return

import OAI.NumberTheory.Langlands.DG.Pointwise

/-!
# Enhanced return

The packet return linearizes to an arrow. Lift this arrow
(along a marking avatar), then it is invertible since its
precomposition is packetwise invertible. Finally, apply
tester-reply whiskering.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open _root_.CategoryTheory DG

structure ReturningTools : Prop where
  full {ι : Type} (S : Test ι) : (S.embed.pre S.T).h.Full
  faithful {ι : Type} (S : Test ι) : (S.embed.pre S.T).h.Faithful
  linRet {ι : Type} {S : Test ι} (m : S.Push) (η : m.move.f ⟶ 𝟭 S.Packet) :
    ∃ w : m.move.lin ⟶ (lin S.Packet).eta,
      ∀ a, atV w a = (lin.ι _).map (η.app a)

variable {ι : Type} {S : Test ι}

set_option backward.isDefEq.lazyProjDelta false

private lemma preSurj (h : ReturningTools)
    {F G : Enh S.T S.T} (f : F.comp S.embed ⟶ G.comp S.embed) :
    ∃ g : F ⟶ G, preMap S.embed g = f :=
  letI := h.full S
  ⟨_, (S.embed.pre S.T).h.map_preimage f⟩

private lemma preIso (h : ReturningTools)
    {F G : Enh S.T S.T} (g : F ⟶ G)
    (u : ∀ a, IsIso (atV g (S.gen.obj a))) : IsIso g := by
  let := h.full S
  let := h.faithful S
  have : IsIso ((S.embed.pre S.T).h.map g) := show IsIso (preMap S.embed g) from
    isIso_of_atV _ (fun a => by rw [atV_preMap]; exact u a)
  exact isIso_of_reflects_iso g (S.embed.pre S.T).h

set_option backward.isDefEq.respectTransparency.types false in
private lemma coreBack (h : ReturningTools)
    (m : S.Push) (η : m.move.f ⟶ 𝟭 S.Packet)
    (units : ∀ t, IsIso (S.gen.map (η.app t)))
    (i : m.move.Avatar m.core.T) :
    ∃ k : m.core.T ≅ S.T.eta,
      ∀ a, atV k.hom (S.gen.obj a) =
        i.onPackets.hom.app a ≫ S.gen.map (η.app a) := by
  obtain ⟨w,d⟩ := h.linRet m η
  have e : S.embed.comp (lin S.Packet).eta = S.T.eta.comp S.embed :=
    (S.embed.comp_eta).trans (DGCat.Obj.eta_comp _).symm
  obtain ⟨g,eq⟩ := preSurj h (i.hom ≫ postMap S.embed w ≫ eqToHom e)
  have back (a) : atV g (S.gen.obj a) =
      i.onPackets.hom.app a ≫ S.gen.map (η.app a) := by
    have j := congrArg (fun f => atV f a) eq
    rw [atV_preMap, atV_comp, atV_comp, atV_postMap,
      atV_eqToHom, d] at j
    rw [← embed_map]
    exact j.trans (congrArg _ (Category.comp_id _))
  have : IsIso g := preIso h g fun a => by
    rw [back]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (i.onPackets.app a).isIso_hom (units _)
  exact ⟨asIso g, back⟩

private lemma replyBack [PushLaw] {F : Enh S.T S.T}
    (k : F ≅ S.T.eta) (C : DGCat.{0}) :
    ∃ i : (F.pre C).enh ≅ (S.Rep C).eta,
      ∀ (X : (S.Rep C).Obj) a,
        (S.atPacket C a).h.map (atV i.hom X) =
          X.h.map (atV k.hom (S.gen.obj a)) := by
  let w := (S.answer C).map k.hom
  have p (X) : atV w X = postMap X k.hom := (PushLaw.reply S C).onV _ _
  have : IsIso w := isIso_of_atV _ fun X => by
    rw [p]
    infer_instance
  have e : (S.T.eta.pre C).enh = (S.Rep C).eta := by
    rw [DGCat.Obj.eta_pre, Strict.id_enh]
  refine ⟨asIso (w ≫ eqToHom e), fun X a => ?_⟩
  rw [atPacket_map]
  change atV (atV (w ≫ eqToHom e) X) (S.gen.obj a) = _
  rw [atV_comp, p, atV_eqToHom, atV_comp, atV_postMap, atV_eqToHom]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency.types false in
theorem ReturningTools.law [PushLaw] (h : ReturningTools) : ReturnLaw where
  turn m η units := by
    obtain ⟨i,s,t,p⟩ := PushLaw.core m
    refine ⟨i.onPackets, ?_, fun C => ?_⟩
    · -- Same marking avatar check as in `Push.core_on`.
      intro a
      have := congrArg (fun u => atV u a) p
      rw [atV_comp, atV_preMap, atV_comp, atV_postMap, atV_eqToHom, t] at this
      exact this.trans ((Category.id_comp _).trans (embed_map _))
    · obtain ⟨k,eq⟩ := coreBack h m η units i
      obtain ⟨j,d⟩ := replyBack k C
      refine ⟨j, fun X a => ?_⟩
      exact (d X a).trans (congrArg X.h.map (eq a))

end OAI.NumberTheory.Langlands.LatticeModifications.Test
