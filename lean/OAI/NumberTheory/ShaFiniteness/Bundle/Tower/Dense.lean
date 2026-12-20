module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lift
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat

/-! A dense map of lattices is onto; at equal rank an isomorphism. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tower
open Filter OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj
variable {D : Stage} {M : D.Motion} {T S : Tower M}

theorem Lat.complete (L : T.Lat) (x : ℕ → T)
    (hx : ∀ n : ℕ, x (n+1) - x n ∈ L.down n) :
    ∃ y, ∀ n : ℕ, y - x n ∈ L.down n := by
  obtain ⟨d,h⟩ := (L.ev_down_le (T.tail 0)).exists
  obtain ⟨z,hz⟩ := Lat.complete_of_small
    ((L.down d).down_anti.comp_monotone (show Monotone ((↑) : ℕ → ℝ) by
      intro a b; exact_mod_cast fun h => h))
    (fun n => by simpa [Lat.tail_down] using Lat.down_mono (n:ℝ) h)
    (fun n => T.roll d (x n)) (fun n => by
      rw [Function.comp_apply,← map_sub, Lat.down_down,add_comm,← Lat.down_down,Lat.roll_mem_down]
      exact hx n)
  obtain ⟨y,rfl⟩ := (T.roll d).surjective z
  exact ⟨y, fun n => by
    rw [← Lat.roll_mem_down (s:=d),map_sub, Lat.down_down,add_comm,← Lat.down_down]; exact hz n⟩


namespace Hom

structure Onto (f : T ⟶ₜ S) (L : T.Lat) (K : S.Lat) : Prop where
  sends : f.Sends L K
  lift : ∀ y ∈ K, ∃ x ∈ L, f x = y

variable {f : T ⟶ₜ S} {L : T.Lat} {K : S.Lat}

theorem Onto.image (h : f.Onto L K) : L.sg.map f.toAdd = K.sg :=
  le_antisymm (AddSubgroup.map_le_iff_le_comap.mpr h.sends) fun _ => h.lift _

theorem Onto.down (h : f.Onto L K) (d) : f.Onto (L.down d) (K.down d) := by
  refine ⟨h.sends.down d,?_⟩
  intro y hy
  obtain ⟨_,h',rfl⟩ := Lat.mem_down.mp hy
  obtain ⟨x,hx,rfl⟩ := h.lift _ h'
  exact ⟨_,Lat.roll_mem_down.mpr hx,f.map_roll ..⟩

theorem Onto.surjective (h : f.Onto L K) : Function.Surjective f := by
  intro y
  obtain ⟨d,hy⟩ := (K.ev_mem_down y).exists
  obtain ⟨x,_,hx⟩ := (h.down d).lift y hy
  exact ⟨x,hx⟩

theorem Sends.onto (hf : f.Sends L K)
    (h : ∀ y ∈ K, ∃ x ∈ L, y - f x ∈ K.down 1) :
    f.Onto L K := by
  refine ⟨hf, ?_⟩
  intro y hy
  let Q (n : ℕ) := {x : T // x ∈ L ∧ y - f x ∈ K.down n}

  have step (n) (x : Q n) : ∃ z : Q (n+1), z.val - x.val ∈ L.down n := by
    obtain ⟨u,hu,e⟩ := Lat.mem_down.mp x.property.2
    obtain ⟨a,ha,k⟩ := h u hu
    have a' : T.roll n a ∈ L.down n := Lat.roll_mem_down.mpr ha
    refine ⟨⟨x.val + T.roll n a, L.add_mem x.property.1
      (L.down_le (Nat.cast_nonneg n) a'), ?_⟩,by simpa using a'⟩
    rw [map_add, ← sub_sub,← e,f.map_roll,← map_sub,
      Nat.cast_add,Nat.cast_one,add_comm,← Lat.down_down,Lat.roll_mem_down]
    exact k
  choose g hg using step
  let x (n) : Q n := Nat.rec (motive:=Q) ⟨0,L.zero_mem,by simpa⟩ g n
  obtain ⟨z,hz⟩ := L.complete (fun n => (x n).val) (fun n => hg n (x n))
  have z₀ : z - (x 0).val ∈ L := by simpa using hz 0
  refine ⟨z, by simpa using L.add_mem z₀ (x 0).property.1, ?_⟩
  apply sub_eq_zero.mp
  apply K.sep_down
  intro a
  obtain ⟨n,hn⟩ := exists_nat_gt a
  apply K.down_anti hn.le
  simpa using (K.down n).sub_mem (hf.down _ (hz n)) (x n).property.2


theorem Onto.iso [D.Strict] (h : f.Onto L K) (rank : T.rank = S.rank) :
    ∃ e : T ≅ₜ S, e.hom = f ∧ e.lat L = K := by
  let w (a b : ℝ) := f.win (h.sends.down a) (h.sends.down b)
  have win (a b : ℝ) : Function.Bijective (w a b) := by
    have surj : Function.Surjective (w a b) := by
      intro y
      obtain ⟨⟨y,hy⟩,rfl⟩ := (K.down a).cls_surj _ y
      obtain ⟨x,hx,rfl⟩ := (h.down a).lift y hy
      exact ⟨_, f.win_cls _ _ ⟨x,hx⟩⟩
    refine ⟨Obj.Hom.ker_eq_bot.mp ?_,surj⟩
    have t := (w a b).rank ⊤
    rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr surj,top_inf_eq,Obj.len_top,Obj.len_top] at t
    have aeq : ((L.down a).window (L.down b)).vol = ((K.down a).window (K.down b)).vol := by
      rw [Lat.vol_window, Lat.vol_window, gap,gap]
      rcases le_total a b with ab|ab
      · rw [inf_eq_right.mpr (L.down_anti ab),inf_eq_right.mpr (K.down_anti ab)]
        simp only [Lat.len_down,rank]; ring
      · rw [inf_eq_left.mpr (L.down_anti ab),inf_eq_left.mpr (K.down_anti ab),sub_self,sub_self]
    rw [aeq] at t
    exact (eq_of_len_eq bot_le (by rw [Cut.len_bot]; linarith)).symm


  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨a,hx,hy⟩ := ((L.ev_mem_down x).and (L.ev_mem_down y)).exists
    apply sub_eq_zero.mp
    refine L.sep_down fun b => ((L.down a).cls_eq_cls _ ⟨x,hx⟩ ⟨y,hy⟩).mp ?_
    apply (win a b).1
    dsimp [w]
    rw [win_cls,win_cls]; congr 1; exact Subtype.ext e
  let g : S →+ T :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).symm.toAddMonoidHom
  have left (x) : g (f x) = x :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).symm_apply_apply _
  have right (y) : f (g y) = y :=
    (AddEquiv.ofBijective f.toAdd ⟨inj,h.surjective⟩).apply_symm_apply _
  have safe : Safe S T g := by
    refine K.frame.safe_of_panes L.frame g (fun a b => ?_)
    let d : ((L.down a).window (L.down b)) ≅ₒ ((K.down a).window (K.down b)) :=
      ⟨w a b,win a b⟩
    refine ⟨d.symm.hom,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := (h.down a).lift y hy
    dsimp only
    rw [left]
    refine ⟨hx, d.injective ?_⟩
    exact (d.apply_symm_apply _).trans (f.win_cls (h.sends.down a) (h.sends.down b) ⟨x,hx⟩).symm


  let e : T ≅ₜ S :=
    ⟨f,⟨g, fun s y => inj (by rw [right,map_roll,right]), safe⟩,left,right⟩
  refine ⟨e,rfl,e.lat_eq h.sends (fun y hy => ?_)⟩
  obtain ⟨x,hx,rfl⟩ := h.lift y hy
  change g (f x) ∈ L
  rwa [left]

end OAI.NumberTheory.ShaFiniteness.Tower.Hom
