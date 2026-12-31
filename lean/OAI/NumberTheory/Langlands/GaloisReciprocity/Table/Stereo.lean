module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Audience

/-!
# Mixed pitches commute
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

section
variable {L : Type} [Lattice L] [BoundedOrder L]

def Cross (x u y v : L) : Prop :=
  x ⊓ (u ⊔ y) ≤ x ⊓ u ⊔ y ∧ v ⊓ (y ⊔ x ⊓ u) ≤ v ⊓ y ⊔ x ⊓ u

lemma cross_split [IsModularLattice L] {x u y v w : L} [IsModularLattice (Set.Iic w)]
    {e f : Event (Set.Iic w)}
    (cross : Cross x u y v)
    (ex : e.yes.val ≤ x) (eu : e.no.val ≤ u)
    (fy : f.yes.val ≤ y) (fv : f.no.val ≤ v)
    (dry : Disjoint w (x ⊓ u ⊔ y ⊓ v)) : e.Splits f.yes := by
  let P := (e.proj f.yes).val
  have le : P ≤ y ⊔ x ⊓ u := by
    rw [sup_comm]
    refine le_trans ?_ cross.1
    rw [sup_comm u,inf_comm x]
    exact inf_le_inf (sup_le_sup fy eu) ex
  have kill : f.no.val ⊓ (y ⊔ x ⊓ u) = ⊥ := by
    refine le_bot_iff.mp (dry (inf_le_left.trans f.no.2) ?_)
    rw [inf_comm y,sup_comm (x ⊓ u)]
    exact (inf_le_inf fv le_rfl).trans cross.2
  refine Event.splits_iff.mpr ?_
  change P ≤ f.yes.val
  have g : w = f.yes.val ⊔ f.no.val := congrArg Subtype.val f.both.sup_eq_top.symm
  calc
    _ ≤ (f.yes.val ⊔ f.no.val) ⊓ (y ⊔ x ⊓ u) :=
      le_inf ((e.proj _).property.trans_eq g) le
    _ = _ := by rw [sup_inf_assoc_of_le _ (fy.trans le_sup_left),kill,sup_bot_eq]

lemma cross_pair {M N : Type} [Lattice M] [BoundedOrder M] [Lattice N] [BoundedOrder N]
    [Ranked L] [Ranked M] [Ranked N] (P : IndepPair L M N) (x u y v) :
    Cross (P.left x) (P.left u) (P.right y) (P.right v) := by
  constructor
  · rw [strip_left, map_inf]
    exact sup_le_sup le_rfl inf_le_right
  · rw [← map_inf]
    change P.swap.left v ⊓ (P.swap.left y ⊔ P.swap.right _) ≤ _
    rw [strip_left,map_inf]
    exact sup_le_sup le_rfl inf_le_right

end

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

abbrev Antenna := (i : ℕ) → (a.rig i).half.e.S.Single

abbrev Spin := ℕ → t.good

variable (p : Spin (t:=t)) (j k : ℤ)

def signal (j : ℤ) b (x : a.Antenna) := a.scene.read p j (a.plug b x)

def stereo (i) : IndepPair (a.rig i).half.e.S.Single (a.rig i).half.e.S.Single
    ((a.d i).wheel (p i)).Single where
  left := (pb (((a.d i).read (p i) j).comp (a.arm i false).s)).toBoundedLatticeHom
  right := (pb (((a.d i).read (p i) k).comp (a.arm i true).s)).toBoundedLatticeHom
  rk_inf _ _ := (a.arms i).left.indep_read _ _ _ _ _

lemma stereo_cross (x u y v) :
    Cross (a.signal p j false x) (a.signal p j false u)
      (a.signal p k true y) (a.signal p k true v) := by
  have c (i) := cross_pair (a.stereo p j k i) (x i) (u i) (y i) (v i)
  exact ⟨a.zoom.monotone (fun i => (c i).1),a.zoom.monotone (fun i => (c i).2)⟩

lemma sf_le {x y} : a.scene.sf x ≤ a.scene.sf y ↔ x ≤ y :=
  a.zoom.beam_le _

variable [Nontrivial R]

def dial (j) := a.audience.push (a.hall.read p j).toBoundedLatticeHom

variable (r : Bool → Q.Row)

/-- Detectors at either ear; cloud has a single strong horizontal representative,
bounding overlaps at every pitch. -/
lemma detectors : ∃ C, Disjoint (a.hall.active p) C ∧ ∀ b l, ∃ x u,
    let e := (a.dial p l).ev {r b}
    e.yes.val ≤ a.signal p l b x ∧ e.no.val ≤ a.signal p l b u ∧
    a.signal p l b x ⊓ a.signal p l b u ≤ C := by
  obtain ⟨h,f⟩ := a.cloud_flat r
  let c := a.scene.hs h
  have g : a.scene.sf c = a.cloud r := (a.scene.sf_hs _).trans f
  refine ⟨a.scene.read p 0 c, ?_, fun b l => ?_⟩
  · have d : Disjoint a.hall.strong c := by
      rw [disjoint_iff,← le_bot_iff,← a.sf_le,map_inf,map_bot,g,a.hall.lift_strong]
      exact (a.cloud_dry r a.hall.horiz a.full_floor).eq_bot.le
    rw [Apex.active,disjoint_iff,← map_inf,d.eq_bot,map_bot]

  obtain ⟨x,px⟩ := a.plug_pos b (r b)
  obtain ⟨u,nu⟩ := a.plug_neg b (r b)
  have m := OrderHomClass.monotone (a.scene.read p l)
  refine ⟨x,u, ?_, ?_, ?_⟩
  · change a.scene.read p l (a.audience.atom (r b)).val ≤ _
    refine m (a.sf_le.mp ?_)
    rw [px]
    exact a.crowd_pos b (r b)
  · change a.scene.read p l (a.audience.cell _).val ≤ _
    refine m (a.sf_le.mp ?_)
    rw [nu]
    exact a.crowd_neg b (r b)
  · have e : a.scene.read p l c = a.scene.read p 0 c := a.scene.read_hs ..
    rw [signal,signal,← map_inf,← e]
    refine m (a.sf_le.mp ?_)
    rw [map_inf,px,nu,g]
    exact a.overlap r b

lemma dial_comm : (a.dial p j).Comm (a.dial p k) := by
  apply Label.comm_atoms
  intro m n
  obtain ⟨C,d,h⟩ := a.detectors p (fun b => if b then n else m)
  obtain ⟨x,u,X,U,O⟩ := h false j
  obtain ⟨y,v,Y,V,P⟩ := h true k
  exact cross_split (f:=((a.dial p k).ev {n})) (a.stereo_cross p j k x u y v)
    X U Y V (d.mono_right (sup_le O P))

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
