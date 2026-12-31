module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Jack

/-!
# Diamond chord transport
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


set_option autoImplicit false

open Lucent
open Depths
open scoped Ac

section
variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

namespace Triad

variable {X Y Z E F G : C} {h : ℝ}
  {x : Sb X} {y : Sb Y} {z : Sb Z} {e : Sb E} {f : Sb F} {g : Sb G}
  {a : Mor Z (X ⋆ₒ Y)} {b : Mor G (E ⋆ₒ F)}

lemma push (p : Triad h a x y z)
    (i : Mor X E) (j : Mor Y F) (k : Mor Z G)
    (comm : k ≫ₐ b = a ≫ₐ i ⋆ₐ j) :
    Triad h b (i.push x) (j.push y) (k.push z) where
  kx := killed_cut_push p.kx _
  ky := killed_cut_push p.ky _
  kz := killed_cut_push p.kz _
  echo := by rw [← Mor.seq_push, comm, Mor.seq_push, p.echo, diamond_push _ _ p.kx p.ky]

lemma diamonds_exchange (hx : Killed h x.obj) (hy : Killed h y.obj)
    (he : Killed h e.obj) (hf : Killed h f.obj) :
    (swap ..).hom.push (diamond h (diamond h x y) (diamond h e f)) =
      diamond h (diamond h x e) (diamond h y f) := by
  change ((sAssoc X Y _).hom ≫ₐ
    aid X ⋆ₐ ((sAssoc ..).inv ≫ₐ
      (sBraid Y E).hom ⋆ₐ aid F ≫ₐ (sAssoc ..).hom) ≫ₐ
    (sAssoc ..).inv).push _ = _
  rw [Mor.seq_push, diamond_assoc hx hy (killed_diamond he _), Mor.seq_push,
    diamond_push _ _ hx (killed_diamond hy _), Mor.aid_push, Mor.seq_push,
    ← diamond_assoc hy he hf, ← Mor.seq_push (sAssoc ..).hom (sAssoc ..).inv,
    IsoA.hom_inv, Mor.aid_push, Mor.seq_push,
    diamond_push _ _ (killed_diamond hy _) hf, diamond_braid _ _ hy he, Mor.aid_push,
    diamond_assoc he hy hf, ← diamond_assoc hx he (killed_diamond hy _),
    ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

lemma tensor (p : Triad h a x y z) (q : Triad h b e f g) :
    Triad h (a ⋆ₐ b ≫ₐ (swap ..).hom) (diamond h x e) (diamond h y f) (diamond h z g) where
  kx := killed_diamond p.kx _
  ky := killed_diamond p.ky _
  kz := killed_diamond p.kz _
  echo := by
    rw [Mor.seq_push, diamond_push _ _ p.kz q.kz, p.echo, q.echo,
      diamonds_exchange p.kx p.ky q.kx q.ky]


open Crystal.Singer

omit [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C]
  [WindowTensor C] in
lemma kill_of_monic {i : Mor X E} (hi : i.Monic)
    (k : Killed h (i.push x).obj) : Killed h x.obj := by
  rw [killed_iff_tail, tail_push, ← i.push_bot] at k
  exact killed_iff_tail.mpr (Function.LeftInverse.injective hi.pull_push k)

lemma reflect {i : Mor X E} {j : Mor Y F} {k : Mor Z G}
    (hi : i.IsIso) (hj : j.IsIso) (hk : k.IsIso)
    (comm : a ≫ₐ i ⋆ₐ j = k ≫ₐ b)
    (p : Triad h b (i.push x) (j.push y) (k.push z)) :
    Triad h a x y z := by
  have hx := kill_of_monic hi.monic p.kx
  have hy := kill_of_monic hj.monic p.ky
  refine ⟨hx, hy, kill_of_monic hk.monic p.kz, ?_⟩
  have iso : (i ⋆ₐ j).IsIso :=
    (@IsoA.tensor _ StarTensor.alt _ _ _ _ hi.iso hj.iso).hom_isIso
  apply Function.LeftInverse.injective iso.monic.pull_push
  rw [diamond_push _ _ hx hy, ← Mor.seq_push, comm, Mor.seq_push, p.echo]

lemma lower {d} (hh : 0 ≤ h) (hd : h ≤ d) (p : Triad d a x y z) :
    Triad h a (tail (d-h) x) (tail (d-h) y) (tail (d-h) z) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ d = h+t := ⟨d-h, sub_nonneg.mpr hd, by ring⟩
  rw [add_sub_cancel_left]

  have k {A : C} (u : Sb A) (ku : Killed (h+t) u.obj) : Killed h (tail t u).obj := by
    rw [killed_iff_tail, ← tail_add ht hh, add_comm]
    exact killed_iff_tail.mp ku
  refine ⟨k _ p.kx, k _ p.ky, k _ p.kz, ?_⟩
  rw [← tail_push, p.echo]
  exact diamond_lower hh ht p.kx p.ky

lemma spectator {A B D : FB C} (e : IsoA D (A ⊗ₒ B)) :
    Triad h (prefArrow h e.hom) ⊤ ⊤ ⊤ where
  kx := (killed_win ..).sub _
  ky := (killed_win ..).sub _
  kz := (killed_win ..).sub _
  echo := by
    rw [prefArrow, Mor.seq_push, Mor.push_top,
      ((win h).map_isIso e.hom_isIso).epic.range,
      diamond_eq (killed_win ..) (killed_win ..),
      Sb.tensor_top]
    simp

end Triad

end

open Crystal.Singer
universe u
variable {I : Type u} {U : UFrame I} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : Aerial C} {a : X.Watt} {b : Y.Watt} {c : Z.Watt}

section
variable [∀ i, Subsingleton (Eval (C i))]

lemma feed_rank {E F G : Booster C} (feed : E.Feeds F G) (i : I) :
    G.rank i = E.rank i * F.rank i := by
  refine ((len (C i)).isIso ((win 1).map_isIso (feed.feed i).hom_isIso)).trans ?_
  have h := rk_speaker (F.bundle i) (killed_win 1 (E.bundle i)) ⊤
  rw [speaker_top] at h
  simp at h
  exact h

lemma pulse_nozzle (x : Cord v a) (i : I) :
    Nozzle (a.gain.rank i) (x.pulse i) where
  bot := x.pulse_bot i
  sup := x.pulse_sup i
  lower t _ := x.pulse_tau i t _
  gap_le _ _ := by rw [x.pulse_gap, mul_comm]

end

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  {x : Cord v a} {y : Cord v b} {z : Cord v c} {i : I} {h : ℝ}


lemma jack_eq (hh : 0 ≤ h) (hd : h ≤ v.W i)
    {m : Sb (x.src i)} (k : Killed h m.obj) :
    (x.jack i).push (x.pulse i m) = diamond h m (tail (v.W i - h) ⊤) := by
  have ky := killed_win (v.W i) (a.gain.bundle i)
  calc
    _ = diamond (v.W i) m ⊤ := by
      rw [x.jack_push, ← playStar (x.killed i), diamond_eq (x.killed i) ky]; rfl
    _ = _ := by
      have e : h + (v.W i - h) = v.W i := by ring
      rw [← show diamond (h + (v.W i - h)) m ⊤ = diamond (v.W i) m
        (⊤ : Sb ((win (v.W i)).obj (a.gain.bundle i))) by rw [e]]
      exact diamond_subdivide hh (sub_nonneg.mpr hd) k (by rw [e]; exact ky.sub _)

lemma Triad.pulse (hh : 0 ≤ h) (hd : h ≤ v.W i)
    {feed f g} (plug : x.Plugged y z feed i f g)
    {m n p} (t : Triad h f m n p) :
    Triad h g (x.pulse i m) (y.pulse i n) (z.pulse i p) := by
  apply reflect (x.jackIso i) (y.jackIso i) (z.jackIso i) plug
  rw [jack_eq hh hd t.kx, jack_eq hh hd t.ky, jack_eq hh hd t.kz]
  exact t.tensor ((spectator (feed.feed i)).lower hh hd)


end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
