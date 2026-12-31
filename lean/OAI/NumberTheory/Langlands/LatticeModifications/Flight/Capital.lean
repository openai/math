module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Voucher
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Collect
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Vault
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Realization of positive credit

Collectors produce seed arrows, before storage. Install these in
the bank by joint conjugation; since the total cut respects its
endomorphisms, they still land in it. Hence obtain the raw Flush
theorem. Finally, this discharges the Funding API.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

open PIT Vault Filter
open scoped Ac

namespace Farm

variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I} {b : Farm M}

lemma passes {u v w} (hu : b.Safe u) (hv : b.Safe v) (hw : b.Safe w)
    (f : Tape M u v) (g : Tape M v w) :
    b.map (f.seq g) = b.map f ≫ₐ b.map g := by
  have cell : (f.seq g).map b.p = (fun i => f.map b.p i ≫ₐ g.map b.p i) := by
    funext i
    change (b.p i).eye.map (M.fire i ((f.val i).seq (g.val i))) = _
    rw [M.fire_seq,(b.p i).eye.map_seq]
    rfl
  unfold map
  rw [← (b.plan.totalIso _ hw).hom_isIso.cancel_right,
    b.plan.totalMap_hom _ _ hu, Mor.seq_assoc, b.plan.totalMap_hom _ _ hv,
    raₐ% b.plan.totalMap_hom _ _ hu hv, cell]
  rw [b.plan.map_seq (b.plan.obj _ hu) (b.plan.obj _ hv) (b.plan.obj _ hw) (f.map b.p) (g.map b.p)]

lemma stays {u} (hu : b.Safe u) : b.map (Tape.id M u) = aid _ := by
  have cell : (Tape.id M u).map b.p = fun _ => aid _ := by
    funext i
    change (b.p i).eye.map (M.fire i (Mat.id _ _ (u i))) = _
    rw [M.fire_id,(b.p i).eye.map_aid]
  unfold map
  rw [← (b.plan.totalIso _ hu).hom_isIso.cancel_right, b.plan.totalMap_hom _ _ hu, cell]
  erw [b.plan.map_aid (b.plan.obj _ hu),Mor.seq_aid,Mor.aid_seq]

abbrev clears (b : Farm M) {a c} (f : Shoot M a c) := b.map (b.carry f)

variable {a c d : Grain M.N}

lemma clears_seq (ha : b.Safe (b.whole a)) (hc : b.Safe (b.whole c)) (hd : b.Safe (b.whole d))
    (f : Shoot M a c) (g : Shoot M c d) :
    b.clears (f.seq g) = b.clears f ≫ₐ b.clears g := by
  change b.map ((f.seq g).tape.wr _) = _
  rw [Shoot.tape_seq,Tape.wr_seq]
  exact passes ha hc hd (b.carry f) (b.carry g)

lemma clears_id (ha : b.Safe (b.whole a)) : b.clears (Shoot.id M a) = aid _ := by
  change b.map ((Shoot.id M a).tape.wr _) = _
  rw [Shoot.tape_id,Tape.wr_id]
  exact stays ha

lemma locked (ha : b.Safe (b.whole a)) (u : Lock M a) : (b.clears u.hom).IsIso :=
  ⟨b.clears u.inv, by rw [← clears_seq ha ha ha, u.hom_inv, clears_id ha],
    by rw [← clears_seq ha ha ha,u.inv_hom, clears_id ha]⟩

lemma install (fair : b.Fair)
    {J : Type} [Fintype J] {A : J → Grain M.N}
    (first : ∀ j, b.Safe (b.whole (A j))) (last : b.Safe (b.whole d))
    (seed : ∀ j, b.Seed (A j) b.c) (target : b.Seed d b.x)
    {k} (p : b.Fund k d) (f : ∀ j, Shoot M (A j) d)
    (paid : ∀ j, (b.clears (f j)).range ≤ p.cut) :
    ∃ g : ∀ j, b.hedge.Arrow (A j) d,
      (∀ j, (b.clears (g j).shoot).range ≤ p.cut) ∧
      (len b.G).sb (Finset.univ.sup fun j => (b.clears (f j)).range) ≤
        (len b.G).sb (Finset.univ.sup fun j => (b.clears (g j).shoot).range) := by
  obtain ⟨u,v,g,sq,support⟩ := secure fair.bank f
  have legal j : b.hedge.Legal (g j) := by
    refine ⟨?_,support j,.of_forall fun _ => trivial⟩
    change ∀ᶠ i in b.U.f, _
    filter_upwards [(seed j).year,target.year] with _ y z
    rw [y,z]
    intro x
    exact sub_le_sub (sub_nonneg.mp (fair.delta.2 x)) le_rfl
  have slide j : b.clears (v j).hom ≫ₐ b.clears (g j) =
      b.clears (f j) ≫ₐ b.clears u.hom := by
    rw [← clears_seq (first j) (first j) last, sq, clears_seq (first j) last last]
  refine ⟨fun j => ⟨g j,legal j⟩,?_,assembly _ _ _ (locked last u).monic slide⟩
  intro j
  change (b.clears (g j)).range ≤ _
  rw [← (locked (first j) (v j)).epic.range_seq,slide,Mor.range_seq]
  exact ((b.clears u.hom).push_mono (paid j)).trans (p.endos _)

theorem flush (fair : b.Fair) : b.Flush := by
  intro k hk hh ε pos
  let low := k - ε / b.h
  have cut : max low 0 < k := max_lt (sub_lt_self k (div_pos pos hh)) hk
  obtain ⟨high,hot,bound⟩ := exists_between cut
  obtain ⟨n,s,h,m,offer⟩ := Saddle.offers fair
    ((le_max_right low 0).trans hot.le) ((le_max_left low 0).trans_lt hot)
  refine ⟨s.g, h.target, fun p => ?_⟩
  obtain ⟨f,paid,size⟩ := Saddle.collect h offer bound p
  obtain ⟨g,meets,big⟩ := install fair (fun t : Fin n × Fin m => h.first t.1)
    h.last (fun t => h.source t.1) h.target p (fun t => (f t).shoot) paid
  unfold low at size
  rw [sub_mul, div_mul_cancel₀ _ hh.ne'] at size
  exact ⟨Fin n × Fin m,inferInstance,fun t => s.a t.1,g,fun t => h.source t.1,meets,size.trans big⟩

end Farm

public theorem capital : FairFundAPI where
  relates fair path _ _ _ _ he hr hz _ _ _ _ source target pay _ budget :=
    Farm.flush_relates path he hr hz source target (Farm.flush fair) fair pay budget

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
