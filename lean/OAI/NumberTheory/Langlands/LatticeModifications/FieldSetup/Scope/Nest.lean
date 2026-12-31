module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Rig

/-!
# The donor nest geometry

A toric template for *fixed* displacement, with label allowed to vary.
This is the compact-range normalization even deep in long configurations;
a local change of marking accounts for the (variable) difference from the
displacement in an absolute reading. `Halo` says that with given limiting
tags, the template can reach a suitable aligned rig.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open _root_.OAI.NumberTheory.Langlands.Witt Tori MGL Tags.String
attribute [local instance] diagLaw

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

structure Nest (_l : S.Scope p) where
  shape : S.QuakeShape
  active : S.Leg → Bool
  D : Cochar S.n S.Emb

variable {l : S.Scope p}

namespace Nest

variable (t : l.Nest)

abbrev cue (z : S.Timbre p) : l.Quake := ⟨t.shape,z⟩
abbrev c := (t.shape.arr false).eta t.active
abbrev Ready : Prop := l.Fits t.shape t.c t.D

def Halo (z : S.Timbre p) : Prop :=
  ∃ r s m β, Quake.Reaches (t.cue z) false r s ∧ r.Arranged s t.active m ∧ r.Lit t.active β

lemma halo_cue {z} (h : t.Halo z) : (t.cue z).Halo := by
  obtain ⟨_,_,_,_,g⟩ := h
  exact ⟨_,_,_,_,_,g⟩

lemma ready (h : GoodD l.perm t.c t.D) : t.Ready :=
  ⟨fun i => Step.matches_eta (t.shape.rank_one i) _,h⟩

abbrev pose (h : t.Ready) (z : S.Timbre p) (B : Stave S.aux ℤ) (d : AutoSpace S.n F) :
    (t.cue z).Pair := (t.cue z).pose h B d

lemma synch (h : t.Ready) {z w} (B d d' s) {r} (e : TagSynch r z w) :
    Synch r ((t.pose h z B d).string s) ((t.pose h w B d').string s) :=
  synch_string h B s e

lemma bound (h : t.Ready) :
    ∃ n : ℕ, ∀ z B d s, ((t.pose h z B d).string s).Bounded n := by
  have red z B d s :
      ((t.pose h z B d).string s |>.lat (Fin.last _)).red =
      Coset.mk _ (dg (powv (Laurent.pu ..) (-t.D))) := by
    change (Coset.mk _ (dg (column l.perm t.c (t.cue z).z t.D
      (passed _ (Fin.last _))))).red = _
    rw [Coset.red_mk,map_dg, passed_final,column_final]
    change Coset.mk _ (dg (vmap Tori.red _)) = _
    rw [(isEnd (t.cue z).clean h.degree).image]
  let z₀ : S.Timbre p := fun _ => Tag.residual ..
  obtain ⟨n,hn⟩ := ((t.pose h z₀ 1 (toAuto 1)).string false).exists_bounded
  refine ⟨n.toNat,fun z B d s => ?_⟩
  rw [Tags.String.Bounded,Coset.Bounded,red]
  have hh := hn.weaken (show n ≤ (n.toNat : ℤ) from by omega)
  rwa [Tags.String.Bounded,Coset.Bounded,red] at hh

