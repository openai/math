module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.ToriNeutral
public import OAI.NumberTheory.Langlands.LatticeModifications.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.DiagClosure

/-!
# An aligned slot

Balanced histograms on both blocks. We pose the slot at any tags, using
the standard diagonal node with prescribed arrangement. In particular
the endpoint has reduction unshifted (standard lattice).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Tori Tags.String

attribute [local instance] diagLaw

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

/-- Input tags. -/
abbrev Timbre (S : FieldSetup F) (p : Nat.Primes) := S.clock.Panel → StringTag p

namespace Scope

structure Rig (l : S.Scope p) where
  shape : S.QuakeShape
  side : Bool
  active : S.Leg → Bool
  copies : S.Emb → ℕ
  valid : ∀ z, (⟨shape,z⟩ : l.Quake).Arranged side active copies

variable {l : S.Scope p}

def Quake.Arranged.rig {q : l.Quake} {s J m}
    (h : q.Arranged s J m) : l.Rig :=
  ⟨q.shape,s,J,m,fun _ => ⟨h.grouped,h.blocks,h.pos,h.inv⟩⟩

namespace Rig

variable (a : l.Rig)

abbrev cue (z : S.Timbre p) : l.Quake := ⟨a.shape,z⟩
abbrev String (z) := (a.cue z).String a.side
abbrev arr := a.shape.arr a.side
abbrev profile := a.arr.profile

lemma aligned (z) : (a.cue z).Arranged a.side a.active a.copies := a.valid z

lemma grouped : a.arr.Grouped a.active :=
  (a.valid (fun _ => Tag.residual ..)).grouped

lemma blocks : a.arr.Blocks a.active a.copies :=
  (a.valid (fun _ => Tag.residual ..)).blocks

lemma pos : ∀ e, 0 < a.copies e :=
  (a.valid (fun _ => Tag.residual ..)).pos

lemma invariant : ∀ e, a.copies (l.perm e) = a.copies e :=
  (a.valid (fun _ => Tag.residual ..)).inv

abbrev c := a.arr.eta a.active

lemma fits : l.Fits a.shape a.c 0 :=
  ⟨fun i => Step.matches_eta (a.shape.rank_one i) _, GoodD.zero _ _ a.blocks.sum_eta⟩

/-- Standard toric center with rational auxiliary frames `B`. -/
def cm (B : Stave S.aux ℤ) (z : S.Timbre p) : a.String z :=
  Tori.string _ _ _ _ _ ((a.cue z).fit_string a.fits _) (castStave B _)

/-- Distinguished node, using reference auxiliary panels. -/
abbrev center := a.cm 1

lemma pose_string (B z d) : ((a.cue z).pose a.fits B d).string a.side = a.cm B z := rfl

lemma neutral : Neutral l.perm a.profile.word := a.blocks.neutral l.perm

lemma cm_last (B z) :
    ((a.cm B z).lat (Fin.last _)).red = Coset.mk _ 1 := by
  change (Coset.mk _ (dg (column l.perm a.c (a.cue z).z 0
    (passed _ (Fin.last _))))).red = _
  rw [Coset.red_mk,map_dg, passed_final,column_final]
  change Coset.mk _ (dg (vmap red _)) = _
  rw [(isEnd (a.cue z).clean a.fits.degree).image, neg_zero,powv_zero,map_one]

lemma cm_bound (B z) : (a.cm B z).Bounded 0 := by
  rw [Tags.String.Bounded,Coset.Bounded,a.cm_last,Coset.between_mk]
  exact Gauge.one_bounded

end Rig

attribute [local instance] diagApprox

lemma synch_string {shape : S.QuakeShape} {c D} (h : l.Fits shape c D)
    {z w : S.Timbre p} (B : Stave S.aux ℤ) (s) {t : ℝ} (e : TagSynch t z w) :
    let q : l.Quake := ⟨shape,z⟩
    let r : l.Quake := ⟨shape,w⟩
    Synch t
      (Tori.string _ _ _ _ _ (q.fit_string h s) (castStave B _))
      (Tori.string _ _ _ _ _ (r.fit_string h s) (castStave B _)) := by
  intro q r
  let d := t / Real.log p.val
  have te (i) : trim d (z i).z = trim d (w i).z := by
    have := e i
    rw [← Tags.comap_depth, Ideal.mem_comap,map_sub] at this
    exact trim_iff.mpr this
  constructor
  · intro j
    change Coset.Close _ (Coset.mk _ (dg (column _ _ q.z _ _)))
      (Coset.mk _ (dg (column _ _ r.z _ _)))
    apply Coset.close_mk_of_congr
    rw [Gauge.Congr,map_dg,map_dg]
    congr 1
    rw [column,column,vmap_vertex,vmap_vertex]
    have b (i) : trim d (q.z i) = trim d (r.z i) := te (.inl i)
    change vertex (factors _ (trim d ∘ q.z)) (vmap (trim d) _) _ =
      vertex (factors _ (trim d ∘ r.z)) (vmap (trim d) _) _
    rw [DiagApprox.eq (isEnd q.clean h.degree) (isEnd r.clean h.degree) b,
      show trim d ∘ q.z = trim d ∘ r.z from funext b]
  · intro i
    apply Coset.close_mk_of_congr
    rw [Gauge.Congr,map_mul,map_mul, Step.map_diag,Step.map_diag]
    congr 2
    exact te (.inr i)

namespace Rig

variable (a : l.Rig)

lemma cm_synch {z w} {t} (e : TagSynch t z w) (B) : Synch t (a.cm B z) (a.cm B w) :=
  synch_string a.fits _ _ e

/-- A center continuing through tags. -/
structure Channel where
  y (z : S.Timbre p) : a.String z
  synch {z w t} : TagSynch t z w → Synch t (y z) (y w)

def toric (B : Stave S.aux ℤ) : a.Channel := ⟨a.cm B, fun e => a.cm_synch e B⟩
