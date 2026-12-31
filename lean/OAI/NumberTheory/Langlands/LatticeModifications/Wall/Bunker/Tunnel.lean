module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.SitePolicy

/-!
# Compatibility across bunkers

A `Tunnel` gives a stage transfer for each farm of a source bunker;
a good tunnel induces a restriction map on sites.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}

open VDivR _root_.CategoryTheory

structure Tunnel (A : Bunker S) (B : Bunker T) where
  go : A.I → B.I
  val (i) : (A.M i).Transplant (B.M (go i))

namespace Tunnel

variable {A : Bunker S} {B : Bunker T}
variable (t : A.Tunnel B)

/-- It suffices for the squares to commute on vertical fees. -/
structure OK : Prop where
  ok (i) : (t.val i).OK
  ratio (i) : ∃ q : ℚ, A.depth i = q * B.depth (t.go i) ∧
    (t.val i).fee (scalar _) = q • scalar _
  compat {i j f} : f ∈ A.moves i j →
    ∃ k, ∃ g ∈ B.moves (t.go i) k, ∃ h ∈ B.moves (t.go j) k,
      ∀ d, g.fee ((t.val i).fee d) = h.fee ((t.val j).fee (f.fee d))

namespace OK

variable {t} (u : t.OK)
include u

lemma effective (i) {d : A.Fee i} (hd : Effective d) : Effective ((t.val i).fee d) := by
  induction hd with
  | eff e => exact ((u.ok i).eff e).effective
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul _ k h => rw [map_smul]; exact h.smul k

lemma disjoint (p : B.Policy) (i) {a b : A.Fee i} (ha : Eff a) (hb : Eff b)
    (h : Disjoint (supp a) (supp b)) :
    Disjoint (supp ((t.val i).fee a)) (supp ((t.val i).fee b)) := by
  apply Set.disjoint_left.mpr
  intro x xa xb
  obtain ⟨y, rfl⟩ := (p.day _).sees ((u.ok i).eff ha) xa
  change y ∈ (B.M _).supp _ at xa xb
  rw [(u.ok i).supp ha] at xa
  rw [(u.ok i).supp hb] at xb
  exact Set.disjoint_left.mp h xa xb

def site (p : B.Policy) (x : B.Site) : A.Site where
  eval i := (x.eval (t.go i)).comp (t.val i).fee
  gauge i := by
    refine ⟨fun hd => (x.gauge _).nonneg (u.effective _ hd), ?_,
      fun ha hb d => (x.gauge _).apart ((u.ok _).eff ha) ((u.ok _).eff hb)
        (u.disjoint p _ ha hb d)⟩
    obtain ⟨q, hq, e⟩ := u.ratio i
    rw [LinearMap.comp_apply, e, map_rat_smul, (x.gauge _).scalar, hq, Rat.smul_def]
  compat {i j f} hf d := by
    obtain ⟨_, _, hg, _, hh, c⟩ := u.compat hf
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      ← x.compat hg, ← x.compat hh, c d]

lemma fee_site (p : B.Policy) (i) (d) (x) :
    A.fee i d (u.site p x) = B.fee (t.go i) ((t.val i).fee d) x := rfl

end OK
end Tunnel

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
