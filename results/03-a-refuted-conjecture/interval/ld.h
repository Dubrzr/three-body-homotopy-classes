// CAPD instancie avec des intervalles a bornes « long double » (64 bits de mantisse, arrondis diriges du x87)
#pragma once
#include "capd/capdlib.h"
#include "arrondi87.h"
#include "capd/intervals/Interval.hpp"
#include "capd/vectalg/Vector.hpp"
#include "capd/vectalg/Matrix.hpp"
#include "capd/vectalg/Vector_Interval.hpp"
#include "capd/vectalg/Matrix_Interval.hpp"
#include "capd/matrixAlgorithms/floatMatrixAlgorithms.hpp"
#include "capd/autodiff/eval.hpp"
#include "capd/autodiff/DagIndexer.hpp"
#include "capd/map/Function.hpp"
#include "capd/map/Map.hpp"
#include "capd/diffAlgebra/C1TimeJet.h"
#include "capd/diffAlgebra/Curve.hpp"
#include "capd/diffAlgebra/Hessian.hpp"
#include "capd/dynsys/OdeSolver.hpp"
#include "capd/dynset/C0AffineSet.hpp"
#include "capd/dynset/C0DoubletonSet.hpp"
#include "capd/dynset/C0TripletonSet.hpp"
#include "capd/dynset/C0HOSet.hpp"
#include "capd/dynset/C1DoubletonSet.hpp"
#include "capd/dynset/C1HOSet.hpp"
#include "capd/dynset/reorganization/FactorReorganization.h"
#include "capd/poincare/AbstractSection.hpp"
#include "capd/poincare/NonlinearSection.h"
#include "capd/poincare/TimeMap.hpp"
#include "capd/poincare/PoincareMap.hpp"
typedef capd::intervals::Interval<long double,Arrondi87> LInterval;
typedef capd::vectalg::Vector<LInterval,0> LVec; typedef capd::vectalg::Matrix<LInterval,0,0> LMat;
typedef capd::map::Map<LMat> LMap; typedef capd::dynsys::OdeSolver<LMap,capd::dynsys::ILastTermsStepControl> LSolver;
typedef capd::poincare::NonlinearSection<LMat> LSection; typedef capd::poincare::PoincareMap<LSolver> LPoincare; typedef capd::poincare::TimeMap<LSolver> LTimeMap;
typedef capd::dynset::C0DoubletonSet<LMat,capd::C0Rect2Policies> LC0Rect2; typedef capd::dynset::C0HOSet<LC0Rect2> LC0HO; typedef capd::dynset::C0TripletonSet<LMat,capd::C0Rect2Policies> LC0Tri; typedef capd::dynset::C0HOSet<LC0Tri> LC0HOTri;
typedef capd::dynset::C1DoubletonSet<LMat,capd::C1Rect2Policies> LC1Rect2; typedef capd::dynset::C1HOSet<LC1Rect2> LC1HO;
