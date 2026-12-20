module
public import OAI.NumberTheory.ShaFiniteness.Initial.Tracks

/-!
# Splicing two strips

Use internal strips with the correct standard parts and exact fares,
in order to apply radix facts in HX. Then align to the canonical bands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


/-- Width w as d + n. -/
structure Splice (u : Cutting) (p : Nat.Primes) (d n w : ℝ) where
  d0 : 0 ≤ d
  n0 : 0 ≤ n
  total : d + n = w
  x : ℝˢ
  z : ℝˢ
  e : ℕˢ
  X : Strip u x
  Z : Strip u z
  left : X.Align (u.band d)
  full : Z.Align (u.band w)
  fare : u.z.fare (std p) e = x
  shift : u.send (u.d.pow p d) = u.z.powMat (std p) e
  cost : HasSt x d
  plus : x + screen n = z

namespace Splice
variable {u : Cutting} {p : Nat.Primes} {d n w : ℝ}

theorem exists_of (u : Cutting) (p) (hd : 0 ≤ d) (hn : 0 ≤ n) (h : d+n = w) :
    Nonempty (Splice u p d n w) := by
  let e := u.fareIdx p d
  let x := u.z.fare (std p) e
  have hx : HasSt x d := u.fareIdx_fare p hd
  have hz : HasSt (x + screen n) w := h ▸ hx.add (st_screen hn)
  have hx0 : 0 ≤ x := (u.z.ht_nonneg _).trans (u.z.ht_powMat (std p) e)
  obtain ⟨X⟩ := Strip.exists_of u hx0 hx.bdd
  obtain ⟨Z⟩ := Strip.exists_of u (add_nonneg hx0 (u.band n).width.1) hz.bdd
  have hw : 0 ≤ w := h ▸ add_nonneg hd hn
  obtain ⟨i⟩ := X.aligned (u.band d) ((hx.eq (st_screen hd)).mp rfl)
  obtain ⟨j⟩ := Z.aligned (u.band w) ((hz.eq (st_screen hw)).mp rfl)
  have ep : u.send (u.d.pow p d) = u.z.powMat (std p) e := by
    rw [u.send_pow, ← u.fareIdx_val p hd]
  exact ⟨⟨hd,hn,h,_,_,e,X,Z,i,j,rfl,ep,hx,rfl⟩⟩

variable (s : Splice u p d n w)

abbrev mat := u.z.powMat (std p) s.e
abbrev pre := s.X.vx s.Z 1
abbrev hop := (u.band n).vx s.Z s.mat

include s in
theorem d_le : d ≤ w := (le_add_of_nonneg_right s.n0).trans s.total.le

theorem le : s.x ≤ₐ[u.z.sharp.v] s.z :=
  .of_le ((le_add_of_nonneg_right (u.band n).width.1).trans s.plus.le)

theorem pass1 : u.z.Pass s.x s.z 1 := s.X.width.pass s.Z.width s.le

theorem sum_le : screen n + u.z.fare (std p) s.e ≤ s.z := by
  rw [add_comm, s.fare, s.plus]

theorem pass2 : u.z.Pass (screen n) s.z s.mat :=
  ⟨(u.band n).width,s.Z.width,u.z.ok_powMat ..,
    .of_le ((add_le_add le_rfl (u.z.ht_powMat ..)).trans s.sum_le)⟩

theorem pre_track : s.X.Track s.Z 1 s.pre := s.X.exact_track s.Z s.pass1 u.send_one

theorem hop_track : (u.band n).Track s.Z (u.d.pow p d) s.hop :=
  (u.band n).exact_track s.Z s.pass2 s.shift

theorem pre_sq (a) : s.full.hom (s.pre a) = u.scroll 1 d w (s.left.hom a) :=
  s.pre_track.sq (u.tracking Op.good_one (by simpa using s.d_le)) s.left s.full a

theorem hop_sq (a) : s.full.hom (s.hop a) = u.scroll (u.d.pow p d) n w a :=
  s.hop_track.sq
    (u.tracking (u.d.good_pow p s.d0) (by rw [u.d.cost_pow p s.d0, add_comm, s.total]))
    (.refl _) s.full a

theorem bijective :
    Function.Bijective (fun a : s.X.B.obj ×ₒ (u.band n).B.obj =>
      s.pre a.1 + s.hop a.2) := by
  let l := s.X.link.cold
  let m := (u.band n).link.cold
  let o := s.Z.link.cold
  let f := u.z.vx s.x s.z 1
  let g := u.z.vx (screen n) s.z s.mat
  have h : (f.copair g).Bijective := by
    unfold g mat
    rw [u.z.powMat_ofNat]
    apply u.z.vx_radix s.X.width (u.band n).width s.Z.width
    · generalize s.e = k
      standardize
      exact pow_pos p.prop.pos _
    · rw [s.plus]; exact .refl _
    · rw [u.z.logSize_power, s.fare]; exact .refl _
  have b := And.intro ((l.prod m).injective o h.1) ((l.prod m).surjective o h.2)
  suffices e : (l.prod m).map o (f.copair g) =
      (l.map o f).comp (Stage.Obj.fst ..) + (m.map o g).comp (Stage.Obj.snd ..) by
    rw [e] at b
    exact b
  rw [← RC.Cold.Link.map_fst l m, ← RC.Cold.Link.map_snd l m,
      ← RC.Cold.Link.map_comp, ← RC.Cold.Link.map_comp, ← RC.Cold.Link.map_add]
  rfl

include s in
theorem radix :
    (u.scroll 1 d w).range ⊓ (u.scroll (u.d.pow p d) n w).range = ⊥ := by
  refine le_bot_iff.mp (fun a h => ?_)
  obtain ⟨g,k⟩ := Stage.Obj.Cut.mem_inf.mp h
  obtain ⟨x,hx⟩ := Stage.Obj.Hom.mem_range.mp g
  obtain ⟨y,hy⟩ := Stage.Obj.Hom.mem_range.mp k
  obtain ⟨x,rfl⟩ := s.left.iso.bijective.2 x
  have e := s.full.iso.bijective.1 ((s.pre_sq x).trans (hx.trans (hy.symm.trans (s.hop_sq y).symm)))
  have r : ((x, 0) : s.X.B.obj ×ₒ (u.band n).B.obj) = (0, y) :=
    s.bijective.1 (show s.pre x + s.hop 0 = s.pre 0 + s.hop y by simp [e])
  have x0 : x = 0 := congrArg (fun z => z.1) r
  exact show a = 0 by rw [← hx,x0,map_zero,map_zero]

end OAI.NumberTheory.ShaFiniteness.Init.Splice
