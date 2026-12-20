module
public import OAI.NumberTheory.RankCircuits.Flags.Drop
public import OAI.NumberTheory.RankCircuits.Flags.BatchPerm
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena


open NSA Growth
set_option synthInstance.maxSize 4096
universe u
variable {g h : Scale} {A B : Arena h} {C D : Arena g}
    {U : A.Obj} {V : B.Obj} {W : C.Obj} {T : D.Obj}

lemma Embeds.fits_iff {f : U.Pt → V.Pt} (p : Embeds f) (x : U.Pt) :
    (f x).Fits g ↔ x.Fits g := by
  simp only [Pt.Fits,p.box]

def Obj.Drop.flank (d : V.Drop W)
    {f : U.Pt → V.Pt} (p : Embeds f)
    {k : W.Pt → T.Pt} (q : Embeds k)
    (lf : Legal f := by legal) (lk : Legal k := by legal) : U.Drop T where
  map x := k (d (f x))
  legal := by
    change Legal (fun x hx => k (d.map' (f x) ((p.fits_iff _).mpr hx)))
    legal
  le := d.le
  pair a b := by
    rw [q.pair, ← p.pair]
    exact d.pair ((p.fits_iff _).mpr a) ((p.fits_iff _).mpr b)
  const t := by rw [p.const,d.const t,q.const]
  add a b := by rw [p.add,d.add ((p.fits_iff _).mpr a) ((p.fits_iff _).mpr b),q.add]
  sup a b := by rw [p.sup,d.sup ((p.fits_iff _).mpr a) ((p.fits_iff _).mpr b),q.sup]
  inf a b := by rw [p.inf,d.inf ((p.fits_iff _).mpr a) ((p.fits_iff _).mpr b),q.inf]
  smul a t := by rw [p.smul,d.smul ((p.fits_iff _).mpr a) t,q.smul]
variable {I : NSA.Obj.{0}} [HFinite I] [Nonempty I] [h.Small I]

lemma Pt.batch_max_d (x y : (U.batch I).Pt) :
    ∃ i, x.d y ≤ (x.atIdx i).d (y.atIdx i) := by
  have l : Legal (fun i => (x.atIdx i).d (y.atIdx i) ^ 2) := by legal
  obtain ⟨i,m⟩ := l.exists_max
  refine ⟨i,le_of_sq_le_sq ?_ (d_nonneg ..)⟩
  rw [batch_d_sq, ← ravg_const (I := I) ((x.atIdx i).d (y.atIdx i) ^ 2)]
  refine ravg_mono.{0} l ?_ ?_
  · legal
  exact m

lemma Pt.batch_max_tail (x y : (U.batch I).Pt) (a : h.R) :
    ∃ i, x.tail y a ≤ (x.atIdx i).tail (y.atIdx i) a :=
  Pt.batch_max_d (x.shift a ⊔ y) y

lemma Pt.batch_tiny_d (_l : g ≤ h) (x y : (U.batch I).Pt)
    (t : ∀ i, g.Tiny ((x.atIdx i).d (y.atIdx i)).val) :
    g.Tiny (x.d y).val := by
  obtain ⟨i,b⟩ := x.batch_max_d y
  rtrop [t i,x.d_nonneg y]

end OAI.NumberTheory.RankCircuits.Arena
