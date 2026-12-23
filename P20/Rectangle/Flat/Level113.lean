module

public import P20.Rectangle.Complement.Final112

@[expose] public section

namespace P20.NS
variable (S : NS) {a b c x y p q : Int} {k l i j n m d e h I J R V T W v s u z r t w : Nat}

structure Level113 (a b x y c p q : Int) (k l d m R V T W r v t w : Nat) : Prop
    extends S.Duo112 a b x y c p q k l d l l m R V T W where
  dm : d+m=k+1
  ll : 2<l
  pc : S.Uses (p+c) b
  qc : S.Uses (q+c) b
  high : Point108 a x y d 1 r v c
  top : Point108 b y x l 1 t w c
  rv : r<R
  tw : t<T
  color : V+W<v ∧ V+W<w

theorem flip113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w) :
    S.Level113 a b x y c q p k l d m R V T W r v t w :=
  ⟨S.mirror112 E.toDuo112,E.dm,E.ll,E.qc,E.pc,E.high,E.top,E.rv,E.tw,E.color⟩

theorem dry113 (E : S.Level113 a b x y c p q k l d m R V T W r v t w)
    (wd : S.F+b=word5 a b x y c s 0 i j 0) : j=0 ∧ s≤R ∧ V=0 := by
  have f := E.f
  have := E.color
  obtain ⟨_,ik,jl,pt⟩ := (S.gateWords108 f.toRect108).mp wd
  have cap := S.cut112 f E.top (by omega) (by omega) pt (by omega) (by omega)
  obtain ⟨hi,hj,ok⟩ := S.touch110 f.toRect108 pt (by omega) (by omega)
  have pure : S.Single (mult c 0) c := by
    intro g hg u0
    have := S.pos u0
    rw [zeroMult] at this
    have := hg.2.1
    omega
  rcases (S.flatIff108 f E.fl hi hj).mp ok with hd|hl
  · have := S.bound112 f pt pure E.high (by omega) (by omega) cap hd hj
    omega
  have := S.bound112 f pt pure f.low (by omega) (by omega) cap hi hl
  omega

end P20.NS
