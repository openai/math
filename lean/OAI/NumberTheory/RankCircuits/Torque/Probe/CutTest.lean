/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Apartment

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

lemma Frame.Marks.le_of_high {F : V.Frame} {a b} {p} (h : F.Marks a p)
    (k : ∀ i, ¬p i → b ≤ F.high i) : b ≤ a := by
  have h' : F.Marks (a ⊔ b) p :=
    ⟨h.legal, fun t => (h.yes t).trans le_sup_left, fun t => sup_le (h.no t) (k _ t)⟩
  exact le_sup_right.trans ((h'.le_iff h).mpr (fun _ _ x => x))

lemma Flag.le_cut_add_test {X Y : V.Flag} {u : V.Sub} {t} :
    u ≤ (X + Y).cut t ↔ ∀ a b, a+b ≤ t → u ≤ X.cut a ⊔ Y.cut b := by
  constructor
  · intro h a b e
    refine h.trans (cut_add_le.mpr ?_)
    intro x y l
    rcases le_total a x with r|r
    · exact inf_le_left.trans ((X.antitone r).trans le_sup_left)
    · exact inf_le_right.trans ((Y.antitone (show b ≤ y by linarith)).trans le_sup_right)
  · intro h
    obtain ⟨F,x,y,_⟩ := X.frame Y
    apply ((x.add y).marks t).le_of_high
    intro i strict
    have m : x.val i + y.val i < t := lt_of_not_ge strict
    obtain ⟨a,xa,e⟩ := exists_between (lt_sub_iff_add_lt.mpr m)
    exact (h a (t-a) (by linarith)).trans (sup_le (x.high xa) (y.high (by linarith)))

end OAI.NumberTheory.RankCircuits.HX.Obj
