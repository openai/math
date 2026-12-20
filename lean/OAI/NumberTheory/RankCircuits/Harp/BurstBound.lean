/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Burst
public import OAI.NumberTheory.RankCircuits.Spectral.Interpolation
public import OAI.NumberTheory.RankCircuits.Spectral.RackMatrix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {A I : NSA.Obj.{0}}
  {X : z.Z.Pt} {u : Line z.E}

open HX
variable [sa : topS.Small A]

section
variable [Camp.main.G.Small A]

def rowWhirr (a : Book z.E A) : (z.Z.rack A).carrier ⟶ₕ z.Z.carrier :=
  Hom.copi (A := fun _ => z.Z.carrier) (fun i => z.whirr (a i))

@[legal] lemma legal_rowWhirr : Legal (rowWhirr z (A:=A)) := by
  unfold rowWhirr; legal

private lemma column (a : Book z.E A) (i) :
    (rowWhirr z a).comp (z.Z.post i) = z.whirr (a i) := by
  simp (disch := licit) [rowWhirr, Arena.Obj.post]

omit [z.Ukulele] in
private lemma columns {f h : (z.Z.rack A).carrier ⟶ₕ z.Z.carrier}
    (g : ∀ i, f.comp (z.Z.post i) = h.comp (z.Z.post i)) : f = h :=
  Hom.pi_left_ext g

variable [Nonempty A] {p : (z.Z.rack A).Pt}

private lemma feed_row (hp : p.Packed (fun _ => X)) (a : Book z.E A) :
    p.feed (rowWhirr z a) X rfl = z.burst X a := by
  apply eq_of_forall_ge_iff; intro Y
  rw [Pt.feed_le, hp.from_bank, burst_le]
  simp only [column]
  exact ⟨fun ⟨e,l⟩ i => z.spit_le.mpr ⟨e i,l⟩,
    fun h => ⟨fun i => (z.spit_le.mp (h i)).1,(z.spit_le.mp (h (Classical.ofNonempty))).2⟩⟩

private lemma leak_row (hp : p.Packed (fun _ => X)) (a : Book z.E A) :
    p.leak (rowWhirr z a) X = z.windfall X a := by
  rw [windfall, ← feed_row z hp, Pt.tr_feed]
end

lemma core_gentle [topS.Small I] [Nonempty I] {p : I → z.Z.Pt}
    (l : Legal p) (h : ∀ i, z.Gentle (p i)) :
    z.Gentle (Pt.core p) := by
  intro a va da; rw [Pt.map_core l]
  rw [show (fun i => z.sound a (p i)) = p from funext (fun i => h i a va da)]

lemma noise_tick {m : ℕˢ} (su : Soft u) (mild : z.Gentle X) (mh : heightS.Mod m)
    (i : HFin m) :
    z.noise (u - tick z.E i) X X = z.noise u X X := by
  rw [← z.spit_windfall, ← z.spit_windfall,
    show u - tick z.E i = u + -tick z.E i by standardize; exact sub_eq_add_neg _ _,
    z.spit_add su (mild.tap_in mh i).neg]

variable [Nonempty A]

lemma burst_bound (mild : z.Gentle X)
    {m : ℕˢ} [topS.Small (HFin m)] [Nonempty (HFin m)] (mh : heightS.Mod m)
    {a : Book z.E A} (t : HFin m → Book z.E A)
    (lt : Legal t) (st : ∀ i, CheapBook (t i)) (su : Soft u)
    (b : Book z.E A) (sb : CheapBook b)
    (step : ∀ i j, a j = t i j + b j * (u - tick z.E i))
    (slope : ∀ i k j, t i j - t k j = b j * (tick z.E i - tick z.E k))
    {F : topS.R} (trials : ∀ i, z.windfall X (t i) ≤ F)
    {C : topS.R} (fee : ∀ k : HFin m → HFin m, Legal k →
      let W := Pt.core (fun i => z.burst X (t (k i)))
      z.noise u W W ≤ C) :
    (topS.res m - 1) * (z.windfall X a - C) ≤ topS.res m * F := by
  have : Camp.main.G.Small A := sa.mono (by trop)
  obtain ⟨r,-,l⟩ := X.exists_box
  obtain ⟨p,hp⟩ := Pt.pack (fun _ : A => X) (-r) (fun _ => l.1)
  have gent (i) := mild.adjoin (z.expand_burst mild (st i))
  suffices h : Pt.Interpolates p X rfl (rowWhirr z a) (fun i => rowWhirr z (t i))
      (rowWhirr z b) C by
    have g (i) : p.leak (rowWhirr z (t i)) X ≤ F := by rw [leak_row z hp]; exact trials i
    simpa [leak_row z hp] using h.uniform g
  refine ⟨by legal, ?_, ?_⟩
  · intro i k ne
    refine ⟨z.whirr (tick z.E i - tick z.E k)⁻¹, ?_, ?_⟩
    · apply columns; intro j
      rw [column, Hom.comp_assoc, Hom.sub_comp, column, column]
      apply z.untune mh ne (st i j) (st k j)
      rw [slope]; standardize; exact mul_comm ..
    · rw [feed_row z hp]
      exact ((gent k).untune mh i k).entry
  · intro i
    refine ⟨z.whirr (u - tick z.E i), ?_, ?_⟩
    · rw [add_comm, ← sub_eq_iff_eq_add]; apply columns; intro j
      rw [Hom.sub_comp, Hom.comp_assoc, column, column, column]
      have h := su.sub (soft_tick z.E mh i)
      rw [step i, z.whirr_add (st i j) ((sb j).mul h), add_sub_cancel_left,
        z.whirr_mul (sb j) h, z.whirr_comm (sb j) h]
    · intro k lk
      simp only [feed_row z hp]
      change z.noise _ _ _ ≤ C
      rw [z.noise_tick su (z.core_gentle (by legal) (fun i => gent (k i))) mh]
      exact fee k lk

end OAI.NumberTheory.RankCircuits.Archive
