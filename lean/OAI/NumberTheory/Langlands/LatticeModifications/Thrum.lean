module

public import OAI.NumberTheory.Langlands.LatticeModifications.Satellite
import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail

/-!
# Propagation along a duet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

namespace Wall

open CFF Berk Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}

lemma Backdrop.pluck [CurvesAPI] [ReadingAPI] [HarborAPI] (b : Backdrop S D T)
    {m} (hb : b.Bounded m) (v : Branch F.K R.k D.F) (hv : v.w ∉ T)
    {w : D.Places} (hw : v.w ≠ w) {r : ℝ} (hr : 0 < r) :
    ∃ U, w ∈ U ∧ ∃ (A : AffinoidAlg F.K) (_ : Nontrivial A)
      (g : Frame F.K U A) (z : A →ₐ[F.K] F.K) (x : (residual S F).Path A),
      g.branch z = v ∧ F.Plucks g z ∧
      x.Harbor r (dockBound R m) ∧ x.tune.Size r ∧ (x.evalTune z).Size 0 ∧
      ∀ y, x.strings y = (b.localTune (g.branch y)).toFramed.strings := by
  classical
  obtain ⟨T',h₁,hv',c,hc,hc'⟩ := HarborAPI.dock F b hb _ hv
  obtain ⟨d,hd,hd'⟩ := ReadingAPI.bound F b
  let U := insert w T'
  have h₂ : T' ⊆ U := Finset.subset_insert _ _
  have hu : w ∈ U := Finset.mem_insert_self ..

  let s := min (r/c) (r/d)
  have hs : 0 < s := by unfold s; positivity
  have hsc : c*s ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hc).mp (min_le_left ..)
  have hsd : d*s ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hd).mp (min_le_right ..)
  obtain ⟨A,g,z,hz,hg,h⟩ := F.pluck hs ⟨_,hu⟩ v (by simpa [U,hw])
  let : Nontrivial A := z.toRingHom.domain_nontrivial
  obtain ⟨x,hx,he,_⟩ := ReadingAPI.path b g (h₁.trans h₂)
  refine ⟨U,hu,A,_,g,z,x,hz,h,?_,?_,?_,he⟩
  · exact (hc' h₂ g hs.le (fun _ hj => hg _ (h₂ hj)) hx).mono hsc le_rfl
  · exact (hd' _ g hs.le (fun _ hj => hg _ (h₂ (h₁ hj))) hx).mono hsd
  · rw [hx.eval_off (by rw [hz]; exact hv)]
    exact Tune.size_mer _

end Wall

namespace FieldSetup.Scope.Mast

open CFF Wall Tags.String Berk MGL
open scoped Berk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Mast} {z : S.Timbre p}
    {D : CFF.FunctionField l.ground.k}

attribute [local instance] algTilt

variable [CurvesAPI] [ReadingAPI] [HarborAPI] [MotionAPI]

def residueSnap {T : Finset D.Places} (b : Backdrop a.solo D T) (i : D.Places) :
    a.Photo l.ground.k :=
  (a.still (b.sat i)).map (D.residue i).toRingHom

abbrev dockN (l : S.Scope p) := Backdrop.dockBound (l.roster Unit)

lemma pluck_actual {T : Finset D.Places} (b : Backdrop a.solo D T)
    {m} (hb : b.Bounded m) {i j : D.Places} (hi : i ∉ T)
    (hj : i ≠ j)
    {x : a.String z} (hx : x.snap = residueSnap b i)
    {r : ℝ} (hr : 0 < r) :
    ∃ U, j ∈ U ∧ ∃ (A : Gale.Sheet p) (g : CFF.Frame l.field.K U A.A)
      (t : A.Pt) (y : (a.scene z).Path A.A),
      l.field.Plucks g t ∧ y.strings t () = x ∧
      y.Harbor r (dockN l m) ∧ y.tune.Size r ∧ (y.evalTune t).Size 0 ∧
      (∀ s, (y.strings s ()).Bounded m) ∧
      (∀ s, (y.strings s ()).snap = residueSnap b (g.branch s).w) := by
  let v := l.field.atPlace i
  obtain ⟨dp,hp,h⟩ := snap_eq.mp ((snap_branch b v).trans hx.symm)
  obtain ⟨dt,ht,ht'⟩ := TagSynch.residual z
  have hz : a.muted.TagsNear (a.scene z) dt := fun _ => ht'.symm _
  obtain ⟨c,hc⟩ := MotionAPI.bounds a.solo

  let d := min dp dt / 2
  let u := min r (d/c)
  have hd : 0 < d := by unfold d; positivity
  have hu : 0 < u := lt_min hr (div_pos hd hc.pos)
  have hur : u ≤ r := min_le_left ..
  have both : d + c*u ≤ min dp dt := by
    have : u*c ≤ d := (le_div_iff₀ hc.pos).mp (min_le_right ..)
    unfold d at *
    linarith
  obtain ⟨U,hj',A,_,g,t,path,hg,hpl,hh,hs,ht,he⟩ := b.pluck hb v hi hj hu
  have near : Scene.CrossNear (C' := a.scene z) (.const (d+c*u)) (path.strings t)
      (fun _ => x : (a.scene z).Strings) := by
    rw [he,hg]
    have hh := h.mono (le_min_iff.mp both).1
    exact ⟨fun _ => hh.lat,fun _ => hh.aux⟩
  obtain ⟨y,hy,hx⟩ := hc.perturb hs hd (hz.mono (le_min_iff.mp both).2) near
  have H (s) : Synch d ((b.localTune (g.branch s)).toFramed.strings ())
      (y.strings s ()) := by
    rw [← he]
    exact ⟨(hy.crossNear s).lat (),(hy.crossNear s).aux ()⟩
  exact ⟨_,hj',Gale.Sheet.of A,g,t,y,hpl, congrFun hx (),
    (hy.harbor hh).mono hur le_rfl,
    (hy.agrees.size hs hd.le).mono hur,
    (hy.agrees.map _).size ht hd.le,
    fun s => ((H s).bounded_iff hd).mp (bounded_branch b hb _),
    fun s => ((H s).symm.snap hd).trans (snap_branch ..)⟩

def Cheap (u : a.U z) (d : AutoSpace S.n F) (price : ℝ) (photo : a.Photo l.ground.k) : Prop :=
  ∃ x : a.String z, x.snap = photo ∧ u d x < price

variable {m : ℤ} {k : ℕ} {C : ℝ}

lemma Tested.ring
    (hm : m ≤ k) (hk : dockN l m ≤ k)
    {u : a.U z} (hu : Tested u k C) {d} (hd : d ∈ Rig.levels S k)
    {T : Finset D.Places} (b : Backdrop a.solo D T)
    (hb : b.Bounded m) {i j : D.Places} (hi : i ∉ T)
    {price} (hx : Cheap u d price (residueSnap b i)) :
    Cheap u d price (residueSnap b j) := by
  rcases eq_or_ne i j with rfl|hj
  · exact hx
  obtain ⟨x,hx,lt⟩ := hx
  let ε := (price - u d x)/4
  have hε : 0 < ε := div_pos (sub_pos.mpr lt) (by norm_num)
  obtain ⟨r,hr,(hu : Tests ..)⟩ := hu
  let r' := min r (ε/(|C|+1))
  have hr' : 0 < r' := by unfold r'; positivity
  have err : C*r' ≤ ε := (mul_le_mul_of_nonneg_right
    (show C ≤ |C|+1 by linarith [le_abs_self C]) hr'.le).trans
    (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right ..))

  obtain ⟨U,hj,A,g,t,y,hg,ht,hh,hs,he,hb,hp⟩ := pluck_actual b hb hi hj hx hr'
  obtain ⟨v,hv,hlo,hhi⟩ := hu.arc d hd A y r' (min_le_left ..) (hh.mono le_rfl hk) hs
    (fun s => (hb s).weaken hm) t he hg.1 ε hε
  obtain ⟨lo,h⟩ := hu.lower d hd
  obtain ⟨s,hj,lt⟩ := hg.2 (-v) hv
    ⟨C*r'-lo,fun s => by
      rw [Pi.neg_apply]
      linarith [h _ ((hb s).weaken hm),hlo s]⟩
    j hj (C*r'-price) (by beta_reduce at hhi; rw [ht] at hhi; rw [Pi.neg_apply]; unfold ε at *; linarith)
  rw [Pi.neg_apply] at lt
  exact ⟨_,(hp s).trans (congrArg _ hj),by linarith [hlo s]⟩

/-- Invariant of bounded paths of snapshots regular at both places. -/
def Stable (a : l.Mast) (m : ℤ) (P : a.Photo l.ground.k → Prop) : Prop :=
  ∀ {D : CFF.FunctionField l.ground.k} (v : Bool → D.Places) (y : a.Photo (Duet.ring v)),
    (y.map (Duet.ring v).val.toRingHom).Genuine l.perm →
    (y.map (Duet.ring v).val.toRingHom).Thin m →
    (P (y.map (Duet.note v false).toRingHom) ↔ P (y.map (Duet.note v true).toRingHom))

theorem Tested.stable [SpreadAPI] (hm : m ≤ k) (hk : dockN l m ≤ k)
    {u : a.U z} (hu : Tested u k C) {d} (hd : d ∈ Rig.levels S k) (price) :
    a.Stable m (Cheap u d price) := by
  intro D v y hg hb
  have H (i j : Bool) : Cheap u d price (y.map (Duet.note v i).toRingHom) →
      Cheap u d price (y.map (Duet.note v j).toRingHom) := by
    obtain ⟨T,hi,b,he⟩ := spread_photo hg (v i)

    have e (i) : residueSnap b (v i) = y.map (Duet.note v i).toRingHom :=
      (snap_branch b (l.field.atPlace (v i))).symm.trans (snap_note b he _ rfl)
    rw [← e,← e]
    exact hu.ring hm hk hd b ((bounded_iff_still ..).mpr (he.symm ▸ hb)) hi
  exact ⟨H _ _,H _ _⟩
